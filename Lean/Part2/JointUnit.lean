import Part2.JointGeometry
import staging.cnd20261026.«fix-bounded-sg».ExponentialPaymentRate
import staging.cnd20261024.net.ConfidenceCube
noncomputable section
open Finset Real MeasureTheory
namespace Part2.JointECND
open CNDPayment QRegret CNDHorizon.BoundedRate
set_option maxHeartbeats 4000000

variable {Ω E : Type*} [m₀ : MeasurableSpace Ω] [Fintype E] [Nonempty E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {K T N : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)] [MeasurableSingletonClass (Fin K)]
  {θ : Fin K → ℝ} {R M D W U L da de dc dg dl Λ : ℝ}
  (m : CNDProbability.M1Model ℱ μ θ R M D)
  (a : ℕ → Fin K → Ω → ℝ)
  (b : Ω → Bank E (Fin K))

def Aligned (L : ℝ) : Prop :=
  ∀ t ω, let z := CNDNet.actualEstimator m t ω
         let ρ := CNDPhysical.pairRadius (fun n i => m.p n i ω) t (R+M+D) L R
         θ ∈ CNDNet.contrastCube z ρ R →
          (fun i => a t i ω) = CNDConfidenceSlabs.canonicalConfidence (Fin K) R m.R_nonneg (z,ρ)

variable (hK : 2 ≤ K) (hT : 1 ≤ T) (hR : 0 < R ∨ (R = 0 ∧ ∀ i, θ i = 0 ∧ ∀ t ω, a t i ω = 0)) (hL : L = CNDNet.paperLc (Fin K) T dc)
    (hc : 0 < dc) (hc' : dc ≤ 1) (align : Aligned m a L)
include hK hT hR hL hc hc' align

theorem zero_gap :
    ∃ G : Set Ω, μ.real Gᶜ ≤ dc ∧ ∀ ω ∈ G, ∀ t < T,
       ExponentialGap.gap (θ:=θ) a (actualRadius m (R+M+D) L) t ω = 0 := by
  by_cases hr : 0 < R
  case neg =>
    obtain ⟨hz,ha⟩ := hR.resolve_left hr
    subst R
    refine ⟨Set.univ,by simpa using hc.le,?_⟩
    intro ω _ t _
    apply (ExponentialGap.epsilon_eq_zero_iff _ _ _).mpr
    intro i j
    unfold actualRadius CNDPhysical.actualSaturatedRadius CNDPhysical.saturatedRadius
    rw [(ha i).1,(ha j).1,(ha i).2,(ha j).2]
    simp
  obtain ⟨G,hG,hh⟩ := CNDNet.actual_confidence_cube_event m T hT
    (by simpa using hK) (by linarith [m.R_nonneg,m.M_nonneg,m.D_nonneg]) hc hc'
  refine ⟨G,hG,?_⟩
  intro ω hω t ht
  have hg := hh ω hω t ht.le
  rw [← hL] at hg
  apply (ExponentialGap.epsilon_eq_zero_iff _ _ _).mpr
  intro i j
  have hi := CNDMainConfidence.canonical_center_saturated_bound _ θ _ R hr hg i j
  have he := align t ω hg
  unfold actualRadius CNDPhysical.actualSaturatedRadius
  have hi' := congrFun he i
  have hj' := congrFun he j
  rw [hi',hj']
  convert hi using 1
  congr 1
  ring

variable (h : Plain m a (actualRadius m (R+M+D) L) b)
  (reg : ∀ ω, (b ω).Regular T U) (cover : ∀ ω, (b ω).Covered T N)
  (he : 0 < de) (he' : de < 1) (hLp : 0 ≤ L)
include h reg cover he he' hLp

theorem E4 :
    μ.real {ω | ∃ path : ℕ → Fin K, ¬ (
      (∑ t ∈ range T, ((∑ i, m.p t i ω * ExponentialPhysical.physical m t i ω) -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      (b ω).expertBudget T N U path + noiseScale T K D de * track T path +
        actualQ m (CNDInformation.canonicalChart (Fin K)) (R+M+D) L 0 T ω)} ≤ dc+de := by
  obtain ⟨G,hG,hgap⟩ := zero_gap m a hK hT hR hL hc hc' align
  have ht := E4_actual m a _ b h hT m.D_nonneg reg cover he he'
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hG ht))
  rintro ω ⟨path,hbad⟩
  by_cases hω : ω ∈ G
  · right
    refine ⟨path, fun hle => hbad ?_⟩
    rw [Fintype.card_fin] at hle
    refine hle.trans (add_le_add le_rfl ?_)
    have hq := actual_gamma_budget m _ CNDInformation.canonicalChart_is_tangentChart
        (R+M+D) L (by linarith [m.R_nonneg,m.M_nonneg,m.D_nonneg]) hLp 0 T ω
    simp only [intervalSum,zero_add] at hq
    refine le_trans ?_ hq
    apply sum_le_sum
    intro t ht'
    rw [hgap ω hω t (mem_range.mp ht'),add_zero]
  · exact Or.inl hω

theorem A5 (hW : 0 ≤ W) (ha : 0 < da) (ha' : da < 1)
    (hlm : ∀ n i, Measurable[m.encoded n]
      (ExponentialPhysical.loss m a (actualRadius m (R+M+D) L) n i))
    (hs : ∀ n ω i j, 0 < m.p n i ω → 0 < m.p n j ω →
      |ExponentialPhysical.loss m a (actualRadius m (R+M+D) L) n i ω -
       ExponentialPhysical.loss m a (actualRadius m (R+M+D) L) n j ω| ≤ 4*W)
    (hg : 0 < dg) (hl : 0 < dl) (hlam : 1 ≤ Λ) (hLΛ : L ≤ K*Λ)
    (hF : paperF K T ≤ Λ) (hg0 : 0 ≤ globalLog dg) (hgΛ : globalLog dg ≤ Λ) :
    μ.real {ω | ∃ path : ℕ → Fin K, ¬ (
      (∑ t ∈ range T, (ExponentialPhysical.physical m t (m.action t ω) ω -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      (b ω).expertBudget T N U path +
        (2*W*sqrt (2*log ((T:ℝ)^2/da)) + noiseScale T K D de)*track T path +
        (156/CNDPhysical.c0)*(R+M+D)*K*sqrt T*Λ^2)} ≤ dc+((dg+dl)+(da+de)) := by
  obtain ⟨G,hG,hgap⟩ := zero_gap m a hK hT hR hL hc hc' align
  have ht := A5_actual m a _ b h hT m.D_nonneg reg cover he he' hW ha ha' hlm hs
  have hp := canonicalPayment_envelope_delta m (R+M+D) L
      (by linarith [m.R_nonneg,m.M_nonneg,m.D_nonneg]) hLp T hg hl
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hG
    ((measureReal_union_le _ _).trans (add_le_add hp ht))))
  rintro ω ⟨path,hbad⟩
  by_contra hx
  have hω : ω ∈ G := by by_contra hnot;exact hx (.inl hnot)
  have hpay := le_of_not_gt (fun h' => hx (.inr (.inl ⟨0,T,le_of_eq (Nat.zero_add T),hT,h'⟩)))
  have hh := ExponentialPaymentRate.canonical_payment_envelope_le m (R+M+D) L Λ dg dl
    hK hT (by linarith [m.R_nonneg,m.M_nonneg,m.D_nonneg]) hlam hLp hLΛ hF hg0 hgΛ ω
  apply hx
  right; right
  refine ⟨path, fun hle => hbad ?_⟩
  rw [Fintype.card_fin] at hle
  refine hle.trans (add_le_add le_rfl (le_trans ?_ (hpay.trans hh)))
  unfold intervalSum
  apply sum_le_sum
  intro t ht'
  rw [hgap ω hω t (mem_range.mp ht'),mul_zero,add_zero,Nat.zero_add]
  exact le_rfl
end Part2.JointECND
