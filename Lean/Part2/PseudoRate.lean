import staging.cnd20261026.«fix-bounded-sg».BoundedRate
import Part2.PseudoBounded
import Part2.PseudoTracking

noncomputable section
open MeasureTheory Finset
open scoped BigOperators
set_option maxHeartbeats 4800000
namespace Part2.CNDHorizon.PseudoBounded
open CNDProcess BoundedPublic BoundedPhysical BoundedConfidence BoundedMain
open CNDPhysicalRegret
variable {d K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {θ : Fin K → ℝ} {R M D : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

open BoundedRate

theorem explicit_rate (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δe : ℝ)
    (hm : CNDHorizon.Bounded.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hc0 : 0 < δc) (hc1 : δc < 1) (he0 : 0 < δe) (he1 : δe < 1) :
    let m := CNDHorizon.Bounded.actualM1Model (d:=d) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δe ∧ ∀ ω ∈ G, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      (156/CNDPhysical.c0)*(R+M+D)*(K:ℝ)*Real.sqrt (T:ℝ)*(paperL0 K T δc 1 1)^2 := by
  intro m
  obtain ⟨G,hG,hprob,hgood⟩ := capped h B hB δc δe hm hK hT0 hT hc hc0 hc1 he0 he1
  refine ⟨G,hG,hprob,?_⟩
  intro ω hw path
  let q := actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω
  let c := (4*R/CNDPhysical.c0)*(T:ℝ)
  have hL := (paper_parameters hK hT0 hc0 hc1.le zero_lt_one le_rfl zero_lt_one le_rfl).2.1
  have hq : 0 ≤ q := by
    by_cases hr : R = 0
    · simp [q,actualBudgetQ,CNDPayment.actualQ,CNDInformation.branchedQ,hr]
    unfold q
    rw [actualQ_positive_R h B _ hB hm hr]
    have hx := (actual_information_bounds h B _ hB hm 0 T ω).1
    have h0 := CNDPhysical.c0_pos
    have hR := h.R_nonneg
    have hH : 0 ≤ R+M+D := by linarith [h.M_nonneg,h.D_nonneg]
    positivity
  refine (hgood ω hw path).trans (add_le_add le_rfl ?_)
  apply actual_cap_curve_rate h B hB δc 1 1 hm hK hT0 hc0 hc1.le zero_lt_one le_rfl zero_lt_one
    le_rfl (min q c) 0 0 T (by omega) hT0 ω le_rfl
  · exact le_trans zero_le_one (paper_parameters hK hT0 hc0 hc1.le zero_lt_one le_rfl zero_lt_one le_rfl).1
  · exact min_le_right _ _
  · rw [mul_zero,add_zero]
    exact (min_le_left _ _).trans (show q ≤ 4*q by linarith)

end Part2.CNDHorizon.PseudoBounded
