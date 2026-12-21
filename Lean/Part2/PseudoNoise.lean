import staging.cnd20261024.payment.IntervalNoiseTails
import staging.cnd20261024.probability.ModelBridge
noncomputable section
open MeasureTheory Filter Finset
open scoped ProbabilityTheory BigOperators
namespace Part2.CNDPayment
variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {θ : ι → ℝ} {R M D : ℝ}
variable (h : CNDProbability.M1Model ℱ μ θ R M D)

def pseudoNoise (k : ι) (n : ℕ) (ω : Ω) :=
  h.error n k ω - ∑ i, h.p n i ω * h.error n i ω

omit [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
theorem pseudoNoise_avg (k : ι) (n : ℕ) (ω : Ω) :
    pseudoNoise h k n ω = ∑ i, h.p n i ω * (h.error n k ω - h.error n i ω) := by
  simp only [pseudoNoise,mul_sub,sum_sub_distrib,← sum_mul,h.p_sum,one_mul]

omit [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
theorem pseudoNoise_measurable (k : ι) (n : ℕ) :
    Measurable[ℱ (n+1)] (pseudoNoise h k n) :=
  (h.error_measurable n k).sub (Finset.measurable_fun_sum _ fun i _ =>
    ((h.p_measurable n i).mono (ℱ.mono (Nat.le_succ n)) le_rfl).mul (h.error_measurable n i))

omit [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
theorem pseudoNoise_bound (k : ι) (n : ℕ) (ω : Ω) :
    |pseudoNoise h k n ω| ≤ 2*D := by
  rw [pseudoNoise_avg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, h.p n i ω * (2*D) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (h.p_nonneg n ω i)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (by linarith [h.error_bound n k ω,h.error_bound n i ω])) (h.p_nonneg n ω i)
    _ = _ := by rw [← sum_mul, h.p_sum,one_mul]

theorem pseudoNoise_centered (k : ι) (n : ℕ) :
    μ[pseudoNoise h k n | ℱ n] =ᵐ[μ] fun _ => 0 := by
  have hi (j : ι) : Integrable (h.error n j) μ :=
    PairConfidence.bounded_integrable ((h.error_measurable n j).mono (ℱ.le _) le_rfl)
      (h.error_bound n j)
  have hc := PairConfidence.conditional_zero_down
    ((h.past_le_pre n).trans (h.pre_le_action n)) (h.action_le n)
    (encodingDifference_condExp h k n)
  have hs : μ[encodingDifference h k n | h.encoded n] =ᵐ[μ] pseudoNoise h k n := by
    have hh := h.encoded_selected_expectation n (fun i ω => h.error n k ω - h.error n i ω)
      (fun i => ((h.error_encoded n k).sub (h.error_encoded n i)).stronglyMeasurable)
      (fun i => (hi k).sub (hi i))
    filter_upwards [hh] with ω hw
    rw [pseudoNoise_avg]
    exact hw
  have ht := condExp_condExp_of_le (μ:=μ) (f:=encodingDifference h k n)
    ((h.past_le_pre n).trans (h.pre_le_encoded n)) ((h.encoded_le_next n).trans (ℱ.le _))
  exact (condExp_congr_ae (m:=ℱ n) hs).symm.trans (ht.trans hc)

theorem pseudoNoise_conditional_mgf (k : ι) (n : ℕ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * pseudoNoise h k n ω)) μ ∧
      μ[fun ω => Real.exp (t * pseudoNoise h k n ω) | ℱ n] ≤ᵐ[μ]
        fun _ => Real.exp ((2 * D) ^ 2 * t ^ 2 / 2) :=
  conditional_hoeffding μ (ℱ.le n) (pseudoNoise h k n)
    ((pseudoNoise_measurable h k n).mono (ℱ.le (n+1)) le_rfl)
    (by linarith [h.D_nonneg]) (pseudoNoise_bound h k n) (pseudoNoise_centered h k n) t

theorem pseudo_interval_tail (k : ι) (u n : ℕ) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | (2 * D) * Real.sqrt (2 * (n : ℝ) * L) < intervalSum (pseudoNoise h k) u n ω}
      ≤ Real.exp (-L) :=
  interval_hoeffding (pseudoNoise_measurable h k) (pseudoNoise_bound h k)
    (fun n t => (pseudoNoise_conditional_mgf h k n t).2)
    (by linarith [h.D_nonneg]) u n hL

theorem pseudo_all_intervals (T : ℕ) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | ∃ k : ι, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      (2 * D) * Real.sqrt (2 * (n : ℝ) * L) < intervalSum (pseudoNoise h k) u n ω}
      ≤ (Fintype.card ι : ℝ) * (T : ℝ) ^ 2 * Real.exp (-L) := by
  let bad : ι × (Fin T × Fin T) → Set Ω := fun kuv => {ω |
    (2 * D) * Real.sqrt (2 * ((kuv.2.2.val + 1 : ℕ) : ℝ) * L) <
      intervalSum (pseudoNoise h kuv.1) kuv.2.1.val (kuv.2.2.val + 1) ω}
  have ht := finite_failure_union bad L (fun kuv => pseudo_interval_tail h kuv.1 kuv.2.1.val (kuv.2.2.val + 1) hL)
  have hsub : {ω | ∃ k : ι, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      (2 * D) * Real.sqrt (2 * (n : ℝ) * L) < intervalSum (pseudoNoise h k) u n ω} ⊆
      {ω | ∃ kuv, ω ∈ bad kuv} := by
    rintro ω ⟨k,u,n,hu,hn,hbad⟩
    refine ⟨(k,(⟨u, by omega⟩, ⟨n - 1, by omega⟩)), ?_⟩
    have hne : n - 1 + 1 = n := by omega
    simpa only [bad, hne] using hbad
  exact (measureReal_mono hsub).trans (by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two, mul_assoc] using ht)

variable [Nonempty ι]
theorem pseudo_all_intervals_delta (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ k : ι, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      (2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((Fintype.card ι : ℝ) * (T : ℝ) ^ 2 / δ)) <
        intervalSum (pseudoNoise h k) u n ω} ≤ δ := by
  by_cases hT : T = 0
  · have heq : {ω | ∃ k : ι, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
        (2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((Fintype.card ι : ℝ) * (T : ℝ) ^ 2 / δ)) <
          intervalSum (pseudoNoise h k) u n ω} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k,u,n,hu,hn,_⟩; omega
    rw [heq]; simpa only [measureReal_empty] using hδ0.le
  have hTr : 1 ≤ (T : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hT
  have hKnat : 1 ≤ Fintype.card ι := Nat.one_le_of_lt Fintype.card_pos
  have hKr : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hKnat
  have hT2 : 1 ≤ (T : ℝ) ^ 2 := by nlinarith
  have hcard : 1 ≤ (Fintype.card ι : ℝ) * (T : ℝ) ^ 2 := by
    simpa only [one_mul] using mul_le_mul hKr hT2 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (Fintype.card ι : ℝ))
  have ht := pseudo_all_intervals h T (failure_log_pos hcard hδ0 hδ1)
  rw [failure_log_identity (by linarith : 0 < (Fintype.card ι : ℝ) * (T : ℝ) ^ 2) hδ0] at ht
  exact ht

end Part2.CNDPayment
