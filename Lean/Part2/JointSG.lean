import Part2.JointGeometry
import staging.cnd20261026.«fix-bounded-sg».ExponentialPaymentRate
import staging.cnd20261024.net.ConfidenceCube
noncomputable section
open Finset Real MeasureTheory
open scoped NNReal
namespace Part2.JointECND.SG
open CNDPayment QRegret CNDHorizon.BoundedRate
set_option maxHeartbeats 4000000

section actual
variable {Ω ι E : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype E] [Nonempty E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {θ : ι → ℝ} {R M D W σ σe U : ℝ} {T N : ℕ}
  (m : CNDProbability.SGModel ℱ μ θ R M D σ σe) (ν : ℝ≥0) (hν : (ν:ℝ)^2=σ^2+σe^2)
  (a : ℕ → ι → Ω → ℝ) (r : ℕ → ι → ι → Ω → ℝ)
  (b : Ω → Bank E ι)
  (h : Plain m.toM1Model a r b) (hT : 0<T)
  (reg : ∀ ω, (b ω).Regular T U) (cover : ∀ ω, (b ω).Covered T N)
  {da de : ℝ} (he : 0 < de) (he' : de < 1)
include h hT hν reg cover he he'

theorem E4_actual :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, ((∑ i, m.p t i ω * ExponentialSGPhysical.physical m t i ω) -
        ExponentialSGPhysical.physical m t (path t) ω)) ≤
      (b ω).expertBudget T N U path + noiseScale T (Fintype.card ι) (ν:ℝ) de * track T path +
        ∑ t ∈ range T, (predictableGamma m.toM1Model r t ω + ExponentialGap.gap (θ := θ) a r t ω))} ≤ de := by
  refine le_trans (measureReal_mono ?_) (E3_SG m a r b ν hν h hT he he')
  rintro ω ⟨path,hbad⟩
  exact ⟨path, fun hle => hbad (hle.trans (add_le_add (add_le_add
    (Bank.expert_path (reg ω) (cover ω) hT path) le_rfl) le_rfl))⟩

theorem A5_actual (hW : 0 ≤ W) (ha : 0 < da) (ha' : da < 1)
    (hlm : ∀ n i, Measurable[m.encoded n] (ExponentialPhysical.loss m.toM1Model a r n i))
    (hspan : ∀ n ω i j, 0 < m.p n i ω → 0 < m.p n j ω →
      |ExponentialPhysical.loss m.toM1Model a r n i ω - ExponentialPhysical.loss m.toM1Model a r n j ω| ≤ 4*W) :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, (ExponentialSGPhysical.physical m t (m.action t ω) ω -
        ExponentialSGPhysical.physical m t (path t) ω)) ≤
      (b ω).expertBudget T N U path +
        (2*W*sqrt (2*log ((T:ℝ)^2/da)) +
          noiseScale T (Fintype.card ι) (ν:ℝ) de)*track T path +
        ∑ t ∈ range T, (ExponentialPhysical.payment m.toM1Model r t ω +
        2 * ExponentialGap.gap (θ := θ) a r t ω))} ≤ da+de := by
  have hz := (measureReal_mono (noise_bad (T := T) (CNDSGMain.noiseDifference m) (2*(ν:ℝ))
    (log ((Fintype.card ι:ℝ)*(T:ℝ)^2/de))) (μ := μ)).trans
      (CNDSGMain.noise_all_intervals_delta m ν hν T he he')
  let act := actualPublicResidual m.toM1Model (ExponentialPhysical.loss m.toM1Model a r)
  let L := log ((T:ℝ)^2/da)
  have hact : μ.real {ω | ¬ Tail T (fun (_ : ι) t => act t ω) (2*W*sqrt (2*L))} ≤ da := by
    refine le_trans (measureReal_mono (noise_bad (fun _ : ι => act) (2*W) L))
      (le_trans (measureReal_mono ?_) (public_all_intervals_delta m.toM1Model
        (ExponentialPhysical.loss m.toM1Model a r) (show 0 ≤ 2*W by positivity) hlm
        (by intro n ω i j hi hj;linarith [hspan n ω i j hi hj]) T ha ha'))
    rintro ω ⟨k,hk⟩
    exact hk
  refine simultaneous _ _ (fun ω path => _ ≤ _) hact hz ?_
  intro ω h₁ h₂ path
  have ht := tracking hT (fun t k => ExponentialSGPhysical.physical m t (m.action t ω) ω -
    ExponentialSGPhysical.physical m t k ω) (fun t k => ExponentialPhysical.proxyRegret m.toM1Model a r k t ω)
    _ (fun t => ExponentialPhysical.payment m.toM1Model r t ω + 2*ExponentialGap.gap (θ:=θ) a r t ω)
    (b ω).envelope _ (by positivity)
    (fun t _ k => by
      dsimp only [act]
      linarith only [sg_step m a r t ω k])
    (fun k u n _ _ => plain_cap m.toM1Model a r b h ω k u n)
    (tail_add (not_not.mp h₁) (not_not.mp h₂)) path
  exact ht.trans (add_le_add (add_le_add (Bank.expert_path (reg ω) (cover ω) hT path) le_rfl) le_rfl)
end actual
variable {Ω E : Type*} [m₀ : MeasurableSpace Ω] [Fintype E] [Nonempty E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {K T N : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)] [MeasurableSingletonClass (Fin K)]
  {θ : Fin K → ℝ} {R M D W σ σe U L da de dc dg dl Λ : ℝ}
  (m : CNDProbability.SGModel ℱ μ θ R M D σ σe) (ν : ℝ≥0) (hν : (ν:ℝ)^2=σ^2+σe^2)
  (a : ℕ → Fin K → Ω → ℝ)
  (b : Ω → Bank E (Fin K))

def Aligned (ν : ℝ≥0) (L : ℝ) : Prop :=
  ∀ t ω, let z := CNDSGNet.actualEstimator m t ω
         let ρ := CNDPhysical.pairRadius (fun n i => m.p n i ω) t (R+M+(ν:ℝ)) L R
         θ ∈ CNDNet.contrastCube z ρ R →
          (fun i => a t i ω) = CNDConfidenceSlabs.canonicalConfidence (Fin K) R m.R_nonneg (z,ρ)

variable (hK : 2 ≤ K) (hT : 1 ≤ T) (hR : 0 < R ∨ (R = 0 ∧ ∀ i, θ i = 0 ∧ ∀ t ω, a t i ω = 0)) (hL : L = 4*CNDNet.paperLc (Fin K) T dc)
    (hc : 0 < dc) (hc' : dc ≤ 1) (align : Aligned m a ν L)
include hν hK hT hR hL hc hc' align

theorem zero_gap :
    ∃ G : Set Ω, μ.real Gᶜ ≤ dc ∧ ∀ ω ∈ G, ∀ t < T,
       ExponentialGap.gap (θ:=θ) a (actualRadius m.toM1Model (R+M+(ν:ℝ)) L) t ω = 0 := by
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
  obtain ⟨G,hG,hh⟩ := CNDSGNet.confidence_cube_event m ν hν T hT
    (by simpa using hK) hc hc'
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

variable (h : Plain m.toM1Model a (actualRadius m.toM1Model (R+M+(ν:ℝ)) L) b)
  (reg : ∀ ω, (b ω).Regular T U) (cover : ∀ ω, (b ω).Covered T N)
  (he : 0 < de) (he' : de < 1) (hLp : 0 ≤ L)
include h reg cover he he' hLp

theorem E4 :
    μ.real {ω | ∃ path : ℕ → Fin K, ¬ (
      (∑ t ∈ range T, ((∑ i, m.p t i ω * ExponentialSGPhysical.physical m t i ω) -
        ExponentialSGPhysical.physical m t (path t) ω)) ≤
      (b ω).expertBudget T N U path + noiseScale T K (ν:ℝ) de * track T path +
        actualQ m.toM1Model (CNDInformation.canonicalChart (Fin K)) (R+M+(ν:ℝ)) L 0 T ω)} ≤ dc+de := by
  obtain ⟨G,hG,hgap⟩ := zero_gap m ν hν a hK hT hR hL hc hc' align
  have ht := E4_actual m ν hν a _ b h hT reg cover he he'
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hG ht))
  rintro ω ⟨path,hbad⟩
  by_cases hω : ω ∈ G
  · right
    refine ⟨path, fun hle => hbad ?_⟩
    rw [Fintype.card_fin] at hle
    refine hle.trans (add_le_add le_rfl ?_)
    have hq := actual_gamma_budget m.toM1Model _ CNDInformation.canonicalChart_is_tangentChart
        (R+M+(ν:ℝ)) L (by linarith [m.M_nonneg, m.R_nonneg,ν.coe_nonneg]) hLp 0 T ω
    simp only [intervalSum,zero_add] at hq
    refine le_trans ?_ hq
    apply sum_le_sum
    intro t ht'
    rw [hgap ω hω t (mem_range.mp ht'),add_zero]
  · exact Or.inl hω

theorem A5 (hW : 0 ≤ W) (ha : 0 < da) (ha' : da < 1)
    (hlm : ∀ n i, Measurable[m.encoded n]
      (ExponentialPhysical.loss m.toM1Model a (actualRadius m.toM1Model (R+M+(ν:ℝ)) L) n i))
    (hs : ∀ n ω i j, 0 < m.p n i ω → 0 < m.p n j ω →
      |ExponentialPhysical.loss m.toM1Model a (actualRadius m.toM1Model (R+M+(ν:ℝ)) L) n i ω -
       ExponentialPhysical.loss m.toM1Model a (actualRadius m.toM1Model (R+M+(ν:ℝ)) L) n j ω| ≤ 4*W)
    (hg : 0 < dg) (hl : 0 < dl) (hlam : 1 ≤ Λ) (hLΛ : L ≤ 4*K*Λ)
    (hF : paperF K T ≤ Λ) (hg0 : 0 ≤ globalLog dg) (hgΛ : globalLog dg ≤ Λ) :
    μ.real {ω | ∃ path : ℕ → Fin K, ¬ (
      (∑ t ∈ range T, (ExponentialSGPhysical.physical m t (m.action t ω) ω -
        ExponentialSGPhysical.physical m t (path t) ω)) ≤
      (b ω).expertBudget T N U path +
        (2*W*sqrt (2*log ((T:ℝ)^2/da)) + noiseScale T K (ν:ℝ) de)*track T path +
        (468/CNDPhysical.c0)*(R+M+(ν:ℝ))*K*sqrt T*Λ^2)} ≤ dc+((dg+dl)+(da+de)) := by
  obtain ⟨G,hG,hgap⟩ := zero_gap m ν hν a hK hT hR hL hc hc' align
  have ht := A5_actual m ν hν a _ b h hT reg cover he he' hW ha ha' hlm hs
  have hp := canonicalPayment_envelope_delta m.toM1Model (R+M+(ν:ℝ)) L
      (by linarith [m.M_nonneg, m.R_nonneg,ν.coe_nonneg]) hLp T hg hl
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hG
    ((measureReal_union_le _ _).trans (add_le_add hp ht))))
  rintro ω ⟨path,hbad⟩
  by_contra hx
  have hω : ω ∈ G := by by_contra hnot;exact hx (.inl hnot)
  have hpay := le_of_not_gt (fun h' => hx (.inr (.inl ⟨0,T,le_of_eq (Nat.zero_add T),hT,h'⟩)))
  have hh := ExponentialPaymentRate.sg_payment_envelope_le m.toM1Model (R+M+(ν:ℝ)) L Λ dg dl
    hK hT (by linarith [m.M_nonneg, m.R_nonneg,ν.coe_nonneg]) hlam hLp hLΛ hF hg0 hgΛ ω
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
end Part2.JointECND.SG
