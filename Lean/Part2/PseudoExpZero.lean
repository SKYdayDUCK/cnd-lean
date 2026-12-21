import Part2.PseudoExp
import staging.cnd20261026.«fix-bounded-sg».ExponentialZeroWidth

/-! K1a at W = B + 2D = 0. Each broadcast has zero span, all
encoding errors vanish, and the path inequality holds pointwise. -/
noncomputable section
open MeasureTheory Finset
open scoped BigOperators

namespace Part2.PseudoExp

open CNDProcess CNDHorizon ExponentialZeroWidth
variable {K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
  {Ω : Type*} [m₀ : MeasurableSpace Ω] {ℱ : Filtration ℕ m₀}
  {θ : Fin K → ℝ} {R M D B : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- No event or switch-count term is needed. The expert weights may
start at arbitrary priors, and the radius scale need only be nonnegative. -/
theorem bounded_K1a_zero (f : BoundedInputs ℱ θ R M D T)
    (L cs rs : ℝ) (d : ExpertData (Fin K) E) (prior : E → ℝ)
    (hm : ExponentialStochastic.FiniteLaws (maps (R+M+D) L R cs rs f.R_nonneg)
      d prior f (μ := μ))
    (hd : d.W = 0) (hL : 0 ≤ L) (hrs : 0 ≤ rs)
    (hB : 0 ≤ B) (hwidth : B + 2*D = 0)
    (hc : ∀ t < T, ∀ ω i j, f.publicCost t j ω - f.publicCost t i ω ≤ B) :
    let m := ExponentialStochastic.model (maps (R+M+D) L R cs rs f.R_nonneg) d prior f hm
    let a := center (R+M+D) L R cs rs f.R_nonneg d prior f.extend.feedback T
    let r := ExponentialZeroWidth.radius (R+M+D) L R cs rs f.R_nonneg d prior f.extend.feedback T
    ∀ ω, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * f.physical t i ω) - f.physical t (path t) ω)) ≤
        ∑ t ∈ range T, (CNDPayment.predictableGamma m r t ω +
          ExponentialGap.gap (θ := θ) a r t ω) := by
  intro m a r ω path
  have hH : 0 ≤ R+M+D := by linarith [f.R_nonneg,f.M_nonneg,f.D_nonneg]
  have hD : D = 0 := by linarith [f.D_nonneg]
  have bridge := bounded_bridge (R+M+D) L R cs rs f.R_nonneg d prior f hm
  apply sum_le_sum
  intro t ht
  have h := mem_range.mp ht
  have hb : ∀ i j, f.extend.feedback.broadcast t ω j - f.extend.feedback.broadcast t ω i ≤ 0 := by
    change ∀ i j, f.extend.broadcast t ω j - f.extend.broadcast t ω i ≤ 0
    rw [f.extend_broadcast h]
    exact bounded_broadcast_zero R f B hwidth hc t h ω
  have hproxy : ExponentialPhysical.proxyRegret m a r (path t) t ω ≤ 0 := by
    unfold ExponentialPhysical.proxyRegret a r
    simp_rw [loss_before (R+M+D) L R cs rs f.R_nonneg d prior f.extend.feedback m bridge t h]
    rw [show m.p t = _ from bridge.p_before t h]
    exact (actual_zero_width_branch (R+M+D) L R cs rs f.R_nonneg d prior f.extend.feedback
      hd hH hL hrs t ω hb).2.2 (path t)
  have hzero (i : Fin K) : m.error t i ω = 0 :=
    abs_nonpos_iff.mp ((m.error_bound t i ω).trans_eq hD)
  have hnoise : CNDPayment.pseudoNoise m (path t) t ω = 0 := by
    simp only [CNDPayment.pseudoNoise,hzero,mul_zero,sum_const_zero,sub_zero]
  have hphys (i : Fin K) : f.physical t i ω = ExponentialPhysical.physical m t i ω := by
    simp only [ExponentialPhysical.physical,m,ExponentialStochastic.model_public _ _ _ _ hm h,
      ExponentialStochastic.model_drift _ _ _ _ hm h]
    rfl
  simp only [hphys]
  have hs := bounded_step m a r t ω (path t)
  rw [hnoise,add_zero] at hs
  exact hs.trans (add_le_of_nonpos_left hproxy)

end Part2.PseudoExp
