import staging.cnd20261026.«fix-bounded-sg».BoundedRate
import Part2.PseudoRate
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

theorem budget_upper (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δe : ℝ)
    (hm : CNDHorizon.Bounded.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData (Nat.clog 2 T) K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hc0 : 0 < δc) (hc1 : δc < 1) (he0 : 0 < δe) (he1 : δe < 1) :
    let m := CNDHorizon.Bounded.actualM1Model (d:=Nat.clog 2 T) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δe ∧ ∀ ω ∈ G, ∀ s : ℕ, ∀ path : ℕ → Fin K, switchCount T path ≤ s →
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (Real.log (4 * (K:ℝ) * (T:ℝ))) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((s+1:ℕ):ℝ)) +
      (156/CNDPhysical.c0)*(R+M+D)*(K:ℝ)*Real.sqrt (T:ℝ)*(paperL0 K T δc 1 1)^2 := by
  intro m
  have ht : T ≤ 2^Nat.clog 2 T := Nat.le_pow_clog (by decide : 1 < 2) T
  obtain ⟨G,hG,hprob,hgood⟩ := explicit_rate h B hB δc δe hm hK hT0 ht hc hc0 hc1 he0 he1
  refine ⟨G,hG,hprob,?_⟩
  intro ω hw s path hs
  refine (hgood ω hw path).trans ?_
  have hd := h.D_nonneg
  have hh := paper_expert_log_bound hK hT0
  gcongr

end Part2.CNDHorizon.PseudoBounded
