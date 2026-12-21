import staging.cnd20261026.«fix-bounded-sg».ExponentialSublinear
import Part2.PseudoTracking
import Part2.PseudoNoise

/-! ECND pseudo-regret. The interval envelope comes from the actual
exponential update. The predictable radius and pair shortfall each enter once. -/
noncomputable section
open MeasureTheory Finset
open scoped BigOperators

namespace Part2.PseudoExp

open ExponentialComposition
variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
  [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {R M D W : ℝ} {T : ℕ}

section Path
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {θ : ι → ℝ} (m : CNDProbability.M1Model ℱ μ θ R M D)
  (a : ℕ → ι → Ω → ℝ) (r : ℕ → ι → ι → Ω → ℝ)
  (v : Trajectory E ι Ω)

/-- Maximal runs, with a general per-round noise and private contribution. -/
theorem path_sum (hv : Laws m a r v T W) (hT : 0 < T)
    (ω : Ω) (loss : ℕ → ι → ℝ) (noise : ι → ℕ → Ω → ℝ)
    (priv : ℕ → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (step : ∀ t < T, ∀ k, loss t k ≤
      ExponentialPhysical.proxyRegret m a r k t ω + noise k t ω + priv t)
    (tail : ∀ k u n, u+n ≤ T → 0 < n →
      CNDPayment.intervalSum (noise k) u n ω ≤ U * Real.sqrt (n : ℝ))
    (path : ℕ → ι) :
    (∑ t ∈ range T, loss t (path t)) ≤
      (∑ j ∈ (SwitchingRuns.partition path T).labels,
        envelope m a r v T W (runStart path T j) (runLength path T j)
          (SwitchingRuns.label path T j) ω) +
      U * Real.sqrt ((T : ℝ) * ((switchCount T path + 1 : ℕ) : ℝ)) +
      ∑ t ∈ range T, priv t := by
  let P := SwitchingRuns.partition path T
  have localBound (j : ℕ) (hj : j ∈ P.labels) :
      (∑ t ∈ P.block j, loss t (path t)) ≤
        envelope m a r v T W (runStart path T j) (runLength path T j)
          (SwitchingRuns.label path T j) ω +
        U * Real.sqrt ((P.block j).card : ℝ) + ∑ t ∈ P.block j, priv t := by
    obtain ⟨hblock, hu, hn⟩ := maximal_run_geometry path T j hj
    change P.block j = _ at hblock
    let k := SwitchingRuns.label path T j
    calc
      _ ≤ ∑ t ∈ P.block j, (ExponentialPhysical.proxyRegret m a r k t ω +
          noise k t ω + priv t) := by
        apply sum_le_sum
        intro t ht
        rw [SwitchingRuns.block_constant path T j hj ht]
        exact step t (mem_range.mp (mem_filter.mp ht).1) k
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib]
        refine add_le_add_right ?_ _
        rw [hblock, Nat.card_Ico, Nat.add_sub_cancel_left,
          sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact add_le_add (actual_interval_envelope m a r v hv _ _ hu k ω) (tail k _ _ hu hn)
  have hs := sum_le_sum localBound
  rw [P.sum_blocks] at hs
  simp only [sum_add_distrib, ← mul_sum] at hs
  rw [P.sum_blocks] at hs
  have hl := mul_le_mul_of_nonneg_left P.sum_sqrt_lengths_le hU
  rw [card_range, show P.labels.card = _ from maximal_run_card path T hT] at hl
  exact hs.trans (add_le_add_right (add_le_add_left hl _) _)

omit [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
theorem bounded_step (t : ℕ) (ω : Ω) (k : ι) :
    (∑ i, m.p t i ω * ExponentialPhysical.physical m t i ω) -
      ExponentialPhysical.physical m t k ω ≤
    ExponentialPhysical.proxyRegret m a r k t ω + CNDPayment.pseudoNoise m k t ω +
      (CNDPayment.predictableGamma m r t ω + ExponentialGap.gap (θ := θ) a r t ω) := by
  let x := fun i => a t i ω
  let p := fun i => m.p t i ω
  let b := fun i j => r t i j ω
  have hid := PseudoTracking.identity θ x p (fun i => m.publicCost t i ω)
    (fun i => m.error t i ω) (fun _ => 0) b (m.drift t ω) (m.p_sum t ω) k
  have hgap := PseudoTracking.excess θ x p b (ExponentialGap.epsilon θ x b)
    (m.p_nonneg t ω) (m.p_sum t ω) (ExponentialGap.coverage_with_gap θ x b) k
  have hg : CNDPhysicalRegret.gamma b p = CNDPayment.predictableGamma m r t ω := by
    simp only [CNDPhysicalRegret.gamma,CNDPayment.predictableGamma,CNDPayment.gamma,
      CNDPayment.rowMean,mul_sum,mul_assoc,p,b]
  rw [hg] at hid
  simp only [CNDPhysicalRegret.physical,CNDPhysicalRegret.avg,mul_zero,sum_const_zero,
    add_zero,sub_zero,zero_add] at hid
  unfold ExponentialPhysical.physical ExponentialPhysical.proxyRegret ExponentialPhysical.loss
    CNDPayment.pseudoNoise ExponentialGap.gap
  unfold x p b at hid hgap
  linarith only [hid,hgap]

end Path

open CNDHorizon ExponentialFinite ExponentialSublinear
variable {K pieces : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {θ : Fin K → ℝ}
  (f : BoundedInputs ℱ θ R M D T) (L : ℝ) (hW : 0 < W)
  (c : ExponentialFinite.Config (K := K) (E := E) T R W)

/-- K1a with the original bounded-input costs, arbitrary configured scales,
and the probability law of this same finite run. -/
theorem bounded_K1a (hm : Protocol f L hW c (μ := μ)) (hL : 0 ≤ L) (hT : 0 < T)
    (hb : ∀ t < T, ∀ ω i j, f.broadcast t ω j - f.broadcast t ω i ≤ W)
    {δe : ℝ} (he : 0 < δe) (he1 : δe < 1) :
    let m := model f L hW c hm
    let a := center f L hW c
    let r := radius f L hW c
    let v := trajectory f L hW c
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δe ∧ ∀ ω ∈ G, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * f.physical t i ω) - f.physical t (path t) ω)) ≤
        (∑ j ∈ (SwitchingRuns.partition path T).labels,
          envelope m a r v T W (runStart path T j) (runLength path T j)
            (SwitchingRuns.label path T j) ω) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) *
          Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
        ∑ t ∈ range T, (CNDPayment.predictableGamma m r t ω +
          ExponentialGap.gap (θ := θ) a r t ω) := by
  intro m a r v
  let Λ := Real.log ((K:ℝ)*(T:ℝ)^2/δe)
  let U := 2*D*Real.sqrt (2*Λ)
  let bad := {ω | ∃ k : Fin K, ∃ u n : ℕ, u+n ≤ T ∧ 0<n ∧
    2*D*Real.sqrt (2*(n:ℝ)*Λ) < CNDPayment.intervalSum (CNDPayment.pseudoNoise m k) u n ω}
  have hbad : μ.real bad ≤ δe := by
    simpa only [bad,Λ,Fintype.card_fin] using CNDPayment.pseudo_all_intervals_delta m T he he1
  refine ⟨(toMeasurable μ bad)ᶜ,(measurableSet_toMeasurable μ _).compl,?_,?_⟩
  · simpa only [compl_compl,measureReal_def,measure_toMeasurable] using hbad
  intro ω hω path
  have hd := f.D_nonneg
  refine path_sum m a r v (compositionLaws f L hW c hm hL hb) hT ω
    (fun t k => (∑ i, m.p t i ω * f.physical t i ω) - f.physical t k ω)
    (CNDPayment.pseudoNoise m)
    (fun t => CNDPayment.predictableGamma m r t ω + ExponentialGap.gap (θ := θ) a r t ω)
    U (by unfold U; positivity) ?_ ?_ path
  · intro t ht k
    have hphys (i : Fin K) : f.physical t i ω = ExponentialPhysical.physical m t i ω :=
      (physical_before f L hW c hm t ht i ω).symm
    simp only [hphys]
    exact bounded_step m a r t ω k
  · intro k u n hu hn
    have ht : CNDPayment.intervalSum (CNDPayment.pseudoNoise m k) u n ω ≤
        2*D*Real.sqrt (2*(n:ℝ)*Λ) :=
      le_of_not_gt fun hx => hω (subset_toMeasurable μ bad ⟨k,u,n,hu,hn,hx⟩)
    unfold U
    rw [show 2*(n:ℝ)*Λ = (n:ℝ)*(2*Λ) by ring,Real.sqrt_mul (Nat.cast_nonneg n)] at ht
    exact ht.trans_eq (by ring)

/-- K2. The probability budgets for realized actions and sampled private
payments do not enter this pseudo-regret inequality. -/
theorem bounded_K2 {δc δe : ℝ}
    (hm : Protocol f (CNDNet.paperLc (Fin K) T δc) hW c (μ := μ))
    (hs : Schedule (trajectory f (CNDNet.paperLc (Fin K) T δc) hW c) T W pieces)
    (hK : 2 ≤ K) (hT : 1 ≤ T)
    (hc : c.confidence_scale = 1) (hr : c.radius_scale = 1)
    (hb : ∀ t < T, ∀ ω i j, f.broadcast t ω j - f.broadcast t ω i ≤ W)
    (hδc : 0 < δc) (hδc1 : δc ≤ 1) (he : 0 < δe) (he1 : δe < 1) :
    let Lc := CNDNet.paperLc (Fin K) T δc
    let m := model f Lc hW c hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δe ∧ ∀ ω ∈ G, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * f.physical t i ω) - f.physical t (path t) ω)) ≤
        ((switchCount T path + 1 : ℕ) : ℝ) * (pieces : ℝ) * expertCost T (Fintype.card E) W +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) *
          Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
        CNDPayment.actualQ m (CNDInformation.canonicalChart (Fin K)) (R+M+D) Lc 0 T ω := by
  intro Lc m
  have hL : 0 ≤ Lc := zero_le_one.trans (CNDNet.paper_Lc_budget (ι:=Fin K) T hδc hδc1).1
  obtain ⟨C,hC,cover⟩ := unit_scale_confidence_event f Lc hW c hm hK hT hc hr hδc hδc1 rfl
  obtain ⟨G,_,hG,good⟩ := bounded_K1a f Lc hW c hm hL hT hb he he1
  let bad := toMeasurable μ (Cᶜ ∪ Gᶜ)
  refine ⟨badᶜ,(measurableSet_toMeasurable μ _).compl,?_,?_⟩
  · have ht := (measureReal_union_le Cᶜ Gᶜ).trans (add_le_add hC hG)
    simpa only [bad,compl_compl,measureReal_def,measure_toMeasurable] using ht
  intro ω hω path
  have hout : ω ∉ Cᶜ ∪ Gᶜ := fun ht => hω (subset_toMeasurable μ _ ht)
  have hωC : ω ∈ C := by by_contra hw; exact hout (.inl hw)
  have hωG : ω ∈ G := by by_contra hw; exact hout (.inr hw)
  have hexpert := path_envelope_le (compositionLaws f Lc hW c hm hL hb) hT hW hs path ω
  refine (good ω hωG path).trans (add_le_add (add_le_add_right hexpert _) ?_)
  have hH : 0 ≤ R+M+D := by linarith [f.R_nonneg,f.M_nonneg,f.D_nonneg]
  have hq := CNDPayment.actual_gamma_budget m _ CNDInformation.canonicalChart_is_tangentChart
    (R+M+D) Lc hH hL 0 T ω
  simp only [CNDPayment.intervalSum,zero_add] at hq
  refine le_trans ?_ hq
  apply sum_le_sum
  intro t ht
  have hz : ExponentialGap.gap (θ := θ) (center f Lc hW c) (radius f Lc hW c) t ω = 0 :=
    (ExponentialGap.epsilon_eq_zero_iff _ _ _).mpr (cover ω hωC t (mem_range.mp ht))
  rw [hz, add_zero]
  unfold CNDPayment.predictableGamma CNDPayment.gamma CNDPayment.rowMean
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (m.p_nonneg t ω i)
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left
    (ExponentialFiniteGap.radius_le_canonical f Lc hW c hm hL hr.le t i j ω)
    (m.p_nonneg t ω j)

end Part2.PseudoExp
