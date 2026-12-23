import Part2.JointRate
import ExactGreedyTransport

noncomputable section
open Finset Real MeasureTheory
namespace Part2.JointECND
open CNDMatrixProx ExactGreedyTransport QRegret CNDPayment
set_option maxHeartbeats 4000000

/-- Consequences of solving the forecasted problem, with the unforecasted loss
    and the actual numbered greedy transport. The primal simplex can have zeros. -/
theorem exact_geometry {n : ℕ}
    (a f b : Fin n → ℝ) (r : Fin n → Fin n → ℝ) (q p : Fin n → ℝ)
    (W D : ℝ) (hr : CND.IsCND r) (hW : 0 ≤ W) (_hD : 0 ≤ D) (hd : D ≤ 2*W)
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hp : p ∈ stdSimplex ℝ (Fin n))
    (hmin : IsMinOn (objective (a+f) r q W) (stdSimplex ℝ (Fin n)) p)
    (hb : ∀ i j, b j - b i ≤ W) (hf : ∀ i j, f i - f j ≤ D) :
    let M := exactRemap q p (gradient (a+f) r p) W (simplex_index_nonempty q hq)
    let l := fun i => prediction a r p i + b i
    (∀ k, score (M k) l - l k ≤ D) ∧
    (∀ i j, 0 < p i → 0 < p j → |l i-l j| ≤ 4*W) ∧
    (∀ j, ∑ k, q k * M k j = p j) := by
  obtain ⟨_,_,hm,hn,hc,_,hg⟩ :=
    original_numbered_remapping_for_minimizer (a+f) r q p W hr hW hq hp hmin
  let M := exactRemap q p (gradient (a+f) r p) W (simplex_index_nonempty q hq)
  let l := fun i => prediction a r p i + b i
  let L := fun i => prediction (a+f) r p i + b i
  have rel (i j : Fin n) : l i - l j = L i - L j + (f j - f i) := by
    simp only [l,L,prediction,gradient,Pi.add_apply];ring
  obtain ⟨ha,hs⟩ := hg b hb
  refine ⟨?_,?_,hc⟩
  · intro k
    change score (M k) l - l k ≤ D
    have he (x : Fin n → ℝ) :
        score (M k) x - x k = ∑ j, M k j * (x j-x k) := by
      simp only [score,mul_sub,sum_sub_distrib,← sum_mul]
      have hk : ∑ j, M k j = 1 := hn k
      rw [hk,one_mul]
    have ha' : score (M k) L ≤ L k := ha k
    rw [he]
    calc
      _ ≤ ∑ j, M k j * (L j - L k + D) := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (by rw [rel];linarith [hf k j]) (hm k j)
      _ ≤ D := by
        simp only [mul_add,sum_add_distrib, ← sum_mul]
        have hk : ∑ j, M k j = 1 := hn k
        rw [← he, hk, one_mul]
        linarith
  · intro i j hi hj
    change |l i - l j| ≤ 4*W
    have hs' : |L i-L j| ≤ 2*W := hs i j hi hj
    rw [rel,abs_le]
    constructor <;> linarith [abs_le.mp hs', hf i j, hf j i]

variable {Ω ι E : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype E] [Nonempty E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {θ : ι → ℝ} {R M D W U : ℝ} {T N : ℕ}
  (m : CNDProbability.M1Model ℱ μ θ R M D)
  (a : ℕ → ι → Ω → ℝ) (r : ℕ → ι → ι → Ω → ℝ)
  (b : Ω → Bank E ι)
  (h : Plain m a r b) (hT : 0<T) (hd : 0 ≤ D)
  (reg : ∀ ω, (b ω).Regular T U) (cover : ∀ ω, (b ω).Covered T N)
  {da de : ℝ} (he : 0 < de) (he' : de < 1)
include h hT hd reg cover he he'

theorem E4_actual :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, ((∑ i, m.p t i ω * ExponentialPhysical.physical m t i ω) -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      (b ω).expertBudget T N U path + noiseScale T (Fintype.card ι) D de * track T path +
        ∑ t ∈ range T, (predictableGamma m r t ω + ExponentialGap.gap (θ := θ) a r t ω))} ≤ de := by
  refine le_trans (measureReal_mono ?_) (E3 m a r b h hT hd he he')
  rintro ω ⟨path,hbad⟩
  exact ⟨path, fun hle => hbad (hle.trans (add_le_add (add_le_add
    (Bank.expert_path (reg ω) (cover ω) hT path) le_rfl) le_rfl))⟩

theorem A5_actual (hW : 0 ≤ W) (ha : 0 < da) (ha' : da < 1)
    (hlm : ∀ n i, Measurable[m.encoded n] (ExponentialPhysical.loss m a r n i))
    (hspan : ∀ n ω i j, 0 < m.p n i ω → 0 < m.p n j ω →
      |ExponentialPhysical.loss m a r n i ω - ExponentialPhysical.loss m a r n j ω| ≤ 4*W) :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, (ExponentialPhysical.physical m t (m.action t ω) ω -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      (b ω).expertBudget T N U path +
        (2*W*sqrt (2*log ((T:ℝ)^2/da)) +
          noiseScale T (Fintype.card ι) D de)*track T path +
        ∑ t ∈ range T, (ExponentialPhysical.payment m r t ω +
        2 * ExponentialGap.gap (θ := θ) a r t ω))} ≤ da+de := by
  have hz := (measureReal_mono (noise_bad (T := T) (encodingDifference m) (2*D)
    (log ((Fintype.card ι:ℝ)*(T:ℝ)^2/de))) (μ := μ)).trans
      (encoding_all_intervals_delta m T he he')
  let act := actualPublicResidual m (ExponentialPhysical.loss m a r)
  let L := log ((T:ℝ)^2/da)
  have hact : μ.real {ω | ¬ Tail T (fun (_ : ι) t => act t ω) (2*W*sqrt (2*L))} ≤ da := by
    refine le_trans (measureReal_mono (noise_bad (fun _ : ι => act) (2*W) L))
      (le_trans (measureReal_mono ?_) (public_all_intervals_delta m
        (ExponentialPhysical.loss m a r) (show 0 ≤ 2*W by positivity) hlm
        (by intro n ω i j hi hj;linarith [hspan n ω i j hi hj]) T ha ha'))
    rintro ω ⟨k,hk⟩
    exact hk
  refine simultaneous _ _ (fun ω path => _ ≤ _) hact hz ?_
  intro ω h₁ h₂ path
  have ht := tracking hT (fun t k => ExponentialPhysical.physical m t (m.action t ω) ω -
    ExponentialPhysical.physical m t k ω) (fun t k => ExponentialPhysical.proxyRegret m a r k t ω)
    _ (fun t => ExponentialPhysical.payment m r t ω + 2*ExponentialGap.gap (θ:=θ) a r t ω)
    (b ω).envelope _ (by positivity)
    (fun t _ k => by
      dsimp only [act]
      linarith only [ExponentialGap.physical_step_le_with_gap m a r t ω k])
    (fun k u n _ _ => plain_cap m a r b h ω k u n)
    (tail_add (not_not.mp h₁) (not_not.mp h₂)) path
  exact ht.trans (add_le_add (add_le_add (Bank.expert_path (reg ω) (cover ω) hT path) le_rfl) le_rfl)
end Part2.JointECND
