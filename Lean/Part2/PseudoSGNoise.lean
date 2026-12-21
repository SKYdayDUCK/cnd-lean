import staging.cnd20261025.sg.NoiseEvents
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
open MeasureTheory Filter Finset
open scoped ProbabilityTheory BigOperators NNReal
set_option maxHeartbeats 1600000
namespace Part2.CNDSGMain
open CNDPayment
variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {θ : ι → ℝ} {R M D σ σe : ℝ}
variable (h : CNDProbability.SGModel ℱ μ θ R M D σ σe)


def pseudoDifference (k : ι) (n : ℕ) (ω : Ω) :=
  ∑ i, h.p n i ω * (h.combinedNoise n i ω - h.combinedNoise n k ω)

theorem pseudoDifference_measurable (k : ι) (n : ℕ) :
    Measurable[ℱ (n+1)] (pseudoDifference h k n) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((h.p_measurable n i).mono (ℱ.mono (Nat.le_succ _)) le_rfl).mul
      (((h.combined_measurable n i).sub (h.combined_measurable n k)).mono (h.encoded_le_next n) le_rfl)

theorem pseudo_jensen (k : ι) (n : ℕ) (t : ℝ) :
    (fun ω => Real.exp (t * pseudoDifference h k n ω)) ≤ᵐ[μ]
      μ[fun ω => Real.exp (t * noiseDifference h k n ω) | h.encoded n] := by
  let f : ι → Ω → ℝ := fun i ω => Real.exp (t * (h.combinedNoise n i ω - h.combinedNoise n k ω))
  have hs := h.toM1Model.encoded_selected_expectation n f
    (fun i => (((h.combined_measurable n i).sub (h.combined_measurable n k)).const_mul t).exp.stronglyMeasurable)
    (fun i => pair_exp_integrable h n i k t)
  filter_upwards [hs] with ω hw
  refine le_trans ?_ (le_of_eq hw.symm)
  have hj := convexOn_exp.map_sum_le (p := fun i => t*(h.combinedNoise n i ω - h.combinedNoise n k ω))
    (w := fun i => h.p n i ω) (fun i _ => h.p_nonneg n ω i) (h.p_sum n ω) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  refine le_trans (le_of_eq ?_) hj
  unfold pseudoDifference
  rw [mul_sum]
  exact congrArg Real.exp (sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

theorem pseudoDifference_exp_integrable (k : ι) (n : ℕ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * pseudoDifference h k n ω)) μ := by
  refine Integrable.mono' (g := μ[fun ω => Real.exp (t * noiseDifference h k n ω) | h.encoded n]) integrable_condExp
    ((((pseudoDifference_measurable h k n).mono (ℱ.le _) le_rfl).const_mul t).exp.aestronglyMeasurable) ?_
  simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using pseudo_jensen h k n t

theorem pseudoDifference_conditional_mgf (ν : ℝ≥0) (hν : (ν : ℝ)^2 = σ^2 + σe^2)
    (k : ι) (n : ℕ) (t : ℝ) :
    μ[fun ω => Real.exp (t * pseudoDifference h k n ω) | ℱ n] ≤ᵐ[μ]
      fun _ => Real.exp ((2*(ν:ℝ))^2*t^2/2) := by
  have hm := condExp_mono (m := ℱ n) (pseudoDifference_exp_integrable h k n t)
    integrable_condExp (pseudo_jensen h k n t)
  have ht := condExp_condExp_of_le (μ := μ) (f := fun ω => Real.exp (t * noiseDifference h k n ω))
    ((h.past_le_pre n).trans (h.pre_le_encoded n)) ((h.encoded_le_next n).trans (ℱ.le (n+1)))
  filter_upwards [hm,ht,noiseDifference_conditional_mgf h ν hν k n t] with ω ha hb hc
  exact ha.trans (hb.le.trans hc)

theorem pseudo_interval_tail (ν : ℝ≥0) (hν : (ν:ℝ)^2=σ^2+σe^2)
    (k : ι) (u n : ℕ) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | (2*(ν:ℝ))*Real.sqrt (2*(n:ℝ)*L) < intervalSum (pseudoDifference h k) u n ω} ≤ Real.exp (-L) :=
  interval_hoeffding (pseudoDifference_measurable h k) (pseudoDifference_exp_integrable h k)
    (fun n t => pseudoDifference_conditional_mgf h ν hν k n t) (by positivity) u n hL
theorem pseudo_all_intervals (ν : ℝ≥0) (hν : (ν : ℝ)^2=σ^2+σe^2) (T : ℕ) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | ∃ k : ι, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      (2 * (ν : ℝ)) * Real.sqrt (2 * (n : ℝ) * L) < intervalSum (pseudoDifference h k) u n ω}
      ≤ (Fintype.card ι : ℝ) * (T : ℝ) ^ 2 * Real.exp (-L) := by
  let bad : ι × (Fin T × Fin T) → Set Ω := fun kuv => {ω |
    (2 * (ν : ℝ)) * Real.sqrt (2 * ((kuv.2.2.val + 1 : ℕ) : ℝ) * L) <
      intervalSum (pseudoDifference h kuv.1) kuv.2.1.val (kuv.2.2.val + 1) ω}
  have ht := finite_failure_union bad L (fun kuv => pseudo_interval_tail h ν hν kuv.1 kuv.2.1.val (kuv.2.2.val + 1) hL)
  have hsub : {ω | ∃ k : ι, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      (2 * (ν : ℝ)) * Real.sqrt (2 * (n : ℝ) * L) < intervalSum (pseudoDifference h k) u n ω} ⊆
      {ω | ∃ kuv, ω ∈ bad kuv} := by
    rintro ω ⟨k,u,n,hu,hn,hbad⟩
    refine ⟨(k,(⟨u, by omega⟩, ⟨n - 1, by omega⟩)), ?_⟩
    have hne : n - 1 + 1 = n := by omega
    simpa only [bad, hne] using hbad
  exact (measureReal_mono hsub).trans (by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two, mul_assoc] using ht)

variable [Nonempty ι]
theorem pseudo_all_intervals_delta (ν : ℝ≥0) (hν : (ν : ℝ)^2=σ^2+σe^2) (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ k : ι, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      (2 * (ν : ℝ)) * Real.sqrt (2 * (n : ℝ) * Real.log ((Fintype.card ι : ℝ) * (T : ℝ) ^ 2 / δ)) <
        intervalSum (pseudoDifference h k) u n ω} ≤ δ := by
  by_cases hT : T = 0
  · have heq : {ω | ∃ k : ι, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
        (2 * (ν : ℝ)) * Real.sqrt (2 * (n : ℝ) * Real.log ((Fintype.card ι : ℝ) * (T : ℝ) ^ 2 / δ)) <
          intervalSum (pseudoDifference h k) u n ω} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k,u,n,hu,hn,_⟩; omega
    rw [heq]; simpa only [measureReal_empty] using hδ0.le
  have hTr : 1 ≤ (T : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hT
  have hKnat : 1 ≤ Fintype.card ι := Nat.one_le_of_lt Fintype.card_pos
  have hKr : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hKnat
  have hT2 : 1 ≤ (T : ℝ) ^ 2 := by nlinarith
  have hcard : 1 ≤ (Fintype.card ι : ℝ) * (T : ℝ) ^ 2 := by
    simpa only [one_mul] using mul_le_mul hKr hT2 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (Fintype.card ι : ℝ))
  have ht := pseudo_all_intervals h ν hν T (failure_log_pos hcard hδ0 hδ1)
  rw [failure_log_identity (by linarith : 0 < (Fintype.card ι : ℝ) * (T : ℝ) ^ 2) hδ0] at ht
  exact ht

end Part2.CNDSGMain
