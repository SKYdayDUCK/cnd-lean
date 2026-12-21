import Part2.TrackingWitness
import Part2.PseudoNoise

noncomputable section
open MeasureTheory Finset
open scoped BigOperators
namespace Part2.TrackingLower
variable {N : ℕ} {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]

/-- Eliminate the random environment, keeping the algorithm's original seed law. -/
theorem extract_world (f : Seed → World N → ℝ) (a : ℝ)
    (hf : ∀ u, a ≤ 𝔼 w, f u w)
    (hi : ∀ w, Integrable (fun u => f u w) μ) :
    ∃ w, a ≤ ∫ u, f u w ∂μ := by
  let n := Fintype.card (World N)
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos
  have hall (u : Seed) : (n:ℝ)*a ≤ ∑ w, f u w := by
    have hh := mul_le_mul_of_nonneg_left (hf u) hn.le
    simpa only [n,Fintype.card_mul_expect] using hh
  have hu := integral_mono (μ:=μ) (integrable_const ((n:ℝ)*a))
    (integrable_finset_sum univ (f:=fun w u => f u w) (fun w _ => hi w)) hall
  rw [integral_finset_sum _ (fun w _ => hi w)] at hu
  simp [integral_const,measureReal_def] at hu
  obtain ⟨w,_,hw⟩ := exists_max_image univ (fun w => ∫ u, f u w ∂μ) univ_nonempty
  refine ⟨w,le_of_mul_le_mul_left (hu.trans ?_) hn⟩
  have h0 := sum_le_sum hw
  simpa [n] using h0

theorem randomized_lower_bound (x : Seed → ℕ → World N → ℝ) (hx : ∀ u, causal (x u))
    (hb : ∀ u i w, |x u i w| ≤ 1)
    (hmeas : ∀ i w, Measurable (fun u => x u i w))
    (s : ℕ) (hs : s < N) (B : ℝ) (hB : 0 < B) :
    let q := s+1
    let m := N/q
    let a := B/(2*Real.sqrt 6)*Real.sqrt ((N:ℝ)*q)
    (∃ w, (1:ℝ)/48 ≤ μ.real {u | a/2 ≤ gap B q m (x u) w}) ∧
    (∃ w, a ≤ ∫ u, gap B q m (x u) w ∂μ) := by
  intro q m a
  have hq : 0 < q := Nat.succ_pos _
  have hm : 0 < m := Nat.div_pos hs hq
  have hle : q*m ≤ N := Nat.mul_div_le _ _
  have hn : N ≤ 2*(q*m) := by
    have hmod := Nat.mod_lt N hq
    have hadd : N%q + q*m = N := Nat.mod_add_div _ _
    have l : q ≤ q*m := by simpa using Nat.mul_le_mul_left q (show 1 ≤ m from hm)
    omega
  have ha : a ≤ B/2 * target q m := time_scale q m hn B hB.le
  have gi (w : World N) : Integrable (fun u => gap B q m (x u) w) μ := by
    simp_rw [gap_eq]
    apply Integrable.const_mul
    apply Integrable.add (integrable_const _)
    unfold noise
    apply integrable_finset_sum
    intro i _
    exact (PairConfidence.bounded_integrable (μ:=μ) (hmeas i w) (fun u => hb u i w)).mul_const _
  have gm (w : World N) : Measurable (fun u => gap B q m (x u) w) := by
    simp_rw [gap_eq]
    exact measurable_const.mul (measurable_const.add (measurable_fun_sum _
      fun i _ => (hmeas i w).mul_const _))
  have both := fun u => score_bounds _ (hx u) (hb u) q m hq hm hle
  let A := fun w => {u | a/2 ≤ gap B q m (x u) w}
  have Am (w) : MeasurableSet (A w) := measurableSet_le measurable_const (gm w)
  constructor
  · have hv (u : Seed) : (1:ℝ)/48 ≤ 𝔼 w, (A w).indicator (fun _ => (1:ℝ)) u := by
      refine (tail _ _ (by unfold target; positivity) (both u).1 (both u).2).trans ?_
      apply expect_le_expect
      intro w _
      simp only [Set.indicator,A,Set.mem_setOf_eq,hit,gap_eq]
      split
      · rename_i hh
        rw [if_pos (by linarith [mul_le_mul_of_nonneg_left hh hB.le])]
      · split <;> norm_num
    obtain ⟨w, hw⟩ := extract_world μ
      (fun u w => (A w).indicator (fun _ => (1:ℝ)) u) _ hv
      (fun w => (integrable_const _).indicator (Am w))
    rw [integral_indicator (Am w),setIntegral_const] at hw
    exact ⟨w,by simpa only [smul_eq_mul,mul_one] using hw⟩
  · apply extract_world μ (fun u w => gap B q m (x u) w) _ _ gi
    intro u
    simp_rw [gap_eq]
    rw [← mul_expect]
    exact ha.trans (mul_le_mul_of_nonneg_left (both u).1 (by positivity))
end Part2.TrackingLower
