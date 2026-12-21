import Part2.TrackingPolicy

noncomputable section
open MeasureTheory Finset
namespace Part2.TrackingLower
variable {N K : ℕ} {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]

def bench (s : ℕ) (B : ℝ) (j : Fin K) (w : World N) (a : ℕ → Fin K) : ℝ :=
  ∑ t ∈ range N, if t < (s+1)*(N/(s+1)) then price j B (sign t w) (a t) else 0

def costs (s : ℕ) (B : ℝ) (j : Fin K) (w : World N) : Set ℝ :=
  (bench s B j w) '' {a | legal s a N}

theorem optimal (s : ℕ) (B : ℝ) (j : Fin K) (w : World N) :
    IsLeast (costs s B j w) (sInf (costs s B j w)) := by
  have hne : (costs s B j w).Nonempty := by
    refine ⟨_,fun _ => j,?_,rfl⟩
    change legal s (fun _ => j) N
    simp [legal]
  have hf : (costs s B j w).Finite := by
    let f := fun b : Fin N → Fin K =>
      bench s B j w (fun t => if ht : t<N then b ⟨t,ht⟩ else j)
    apply (Set.finite_range f).subset
    rintro _ ⟨a,_,rfl⟩
    refine ⟨fun t => a t.val,?_⟩
    unfold f bench
    apply sum_congr rfl
    intro t ht
    simp only [dif_pos (mem_range.mp ht)]
  exact ⟨hne.csInf_mem hf, fun _ hx => csInf_le hf.bddBelow hx⟩

def maximumRegret (s : ℕ) (B : ℝ) (j : Fin K) (p : Seed → ℕ → World N → Fin K → ℝ)
    (w : World N) (u : Seed) : ℝ :=
  (∑ t ∈ range N, if t < (s+1)*(N/(s+1)) then
    ∑ i, p u t w i * price j B (sign t w) i else 0) - sInf (costs s B j w)

omit [MeasurableSpace Seed] in
theorem split_gap (s : ℕ) (B : ℝ) (j : Fin K) (p : Seed → ℕ → World N → Fin K → ℝ)
    (w : World N) (a : ℕ → Fin K) (u : Seed) :
    maximumRegret s B j p w u =
      regret s B j p w a u + (bench s B j w a - sInf (costs s B j w)) := by
  unfold maximumRegret regret bench
  have h (q : Prop) [Decidable q] (x y : ℝ) :
      (if q then x-y else 0) = (if q then x else 0) - (if q then y else 0) := by
    split <;> simp
  simp_rw [h]
  rw [sum_sub_distrib]
  ring

omit [MeasurableSpace Seed] in
theorem is_maximum (s : ℕ) (B : ℝ) (j : Fin K) (p : Seed → ℕ → World N → Fin K → ℝ)
    (w : World N) (u : Seed) :
    IsGreatest ((fun a => regret s B j p w a u) '' {a | legal s a N})
      (maximumRegret s B j p w u) := by
  obtain ⟨⟨a,ha,he⟩,hl⟩ := optimal s B j w
  constructor
  · refine ⟨a,ha,?_⟩
    rw [split_gap s B j p w a u,he,sub_self,add_zero]
  · rintro _ ⟨b,hb,rfl⟩
    rw [split_gap s B j p w b u]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hl ⟨b,hb,rfl⟩))

theorem maximum_lower_bound (j k : Fin K) (hne : k ≠ j)
    (p : Seed → ℕ → World N → Fin K → ℝ)
    (hp : ∀ u t w i, 0 ≤ p u t w i) (h1 : ∀ u t w, ∑ i, p u t w i = 1)
    (hc : ∀ u, causal (fun t w => 2*p u t w j-1))
    (hm : ∀ t w, Measurable (fun u => p u t w j))
    (s : ℕ) (hs : s < N) (B : ℝ) (hB : 0 < B) :
    let a := B/(2*Real.sqrt 6)*Real.sqrt ((N:ℝ)*(s+1:ℕ))
    (∃ w, (1:ℝ)/48 ≤ μ.real {u | a/2 ≤ maximumRegret s B j p w u}) ∧
    (∃ w, a ≤ ∫ u, maximumRegret s B j p w u ∂μ) := by
  intro a
  obtain ⟨⟨w,b,hb,hw⟩,⟨v,c,hc',hv⟩⟩ := policy_lower_bound μ j k hne p hp h1 hc hm s hs B hB
  constructor
  · refine ⟨w,hw.trans (measureReal_mono ?_)⟩
    intro u hu
    exact le_trans (show a/2 ≤ regret s B j p w b u from hu)
      ((is_maximum s B j p w u).2 ⟨b,hb,rfl⟩)
  · refine ⟨v,?_⟩
    have hi : Integrable (regret s B j p v c) μ := by
      by_contra hno
      rw [integral_undef hno] at hv
      have hN : 0<N := by omega
      have ha : 0<a := by unfold a; positivity
      exact (not_le.mpr ha) hv
    have hh : 0 ≤ bench s B j v c - sInf (costs s B j v) :=
      sub_nonneg.mpr ((optimal s B j v).2 ⟨c,hc',rfl⟩)
    simp_rw [split_gap s B j p v c]
    rw [integral_add hi (integrable_const _)]
    exact le_trans hv (le_add_of_nonneg_right (integral_nonneg fun _ => hh))

end Part2.TrackingLower
