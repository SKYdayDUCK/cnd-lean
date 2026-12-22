import Part2.PseudoExp
import Part2.ExponentialExperts
import Part2.ExponentialSafeCover
import Part2.ExponentialCorrection
import Part2.CorrectedTree

/-! Appendix Q. The correction is used in expert updates only. All
concentration statements use abstract measurable processes, as in Appendix B. -/
noncomputable section
open MeasureTheory Finset ProbabilityTheory
open scoped BigOperators
namespace Part2.QRegret
open ExponentialComposition CNDPayment
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {T : ℕ} {ι : Type*}

section Transport
variable [Fintype ι]
def score (v l : ι → ℝ) := ∑ i, v i * l i

theorem corrected_score (v l X : ι → ℝ) (g : ℝ) :
    score v (fun i => l i - g * X i) = score v l - g * score v X := by
  simp only [score, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem Q1 (v l X : ι → ℝ) (g r : ℝ) (hnonamp : r ≤ score v l) :
    r ≤ score v (fun i => l i - g * X i) + g * score v X := by
  rw [corrected_score, sub_add_cancel]
  exact hnonamp

theorem balance {E : Type*} [Fintype E] (w : E → ℝ) (v : E → ι → ℝ) (l : ι → ℝ)
    (h : ∀ i, ∑ e, w e * v e i = 0) :
    ∑ e, w e * score (v e) l = 0 := by
  simp only [score, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, h, zero_mul, sum_const_zero]

theorem action_center [DecidableEq ι] (p v : ι → ℝ) (a : ι) :
    score v (fun i => (if i = a then 1 else 0) - p i) = v a - score v p := by
  simp [score, mul_sub, sum_sub_distrib]

theorem span (v l X : ι → ℝ) (g W : ℝ) (hg : 0 ≤ g)
    (h : |score v l| ≤ 2*W) (hx : |score v X| ≤ 2) :
    |score v (fun i => l i - g * X i)| ≤ 2*(W+g) := by
  rw [corrected_score]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg hg]
  nlinarith

end Transport

/-- Hoeffding for the conditional law of a single action, with the history fixed. -/
theorem conditional_law {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] (v : S → ℝ) (hv : AEMeasurable v ν)
    (hb : ∀ᵐ a ∂ν, v a ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    mgf (fun a => v a - ∫ b, v b ∂ν) ν t ≤ Real.exp (t ^ 2 / 2) := by
  have h := (hasSubgaussianMGF_of_mem_Icc hv hb).mgf_le t
  norm_num [Real.norm_eq_abs] at h
  exact h

abbrev Index (ι : Type*) (T : ℕ) := ι × (Σ t : Fin T, Fin (t.val+1))

theorem count [Fintype ι] (T : ℕ) :
    (Fintype.card (Index ι T) : ℝ) = Fintype.card ι * (T : ℝ) * (T+1) / 2 := by
  have h (n : ℕ) : (∑ t ∈ range n, ((t:ℝ)+1)) = (n:ℝ)*(n+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  simp only [Index, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun t => (t:ℝ)+1), h]
  ring

theorem Q2 [Fintype ι] [Nonempty ι] (Y : ι → ℕ → Ω → ℝ)
    (hm : ∀ k n, Measurable[ℱ (n + 1)] (Y k n))
    (hb : ∀ k n ω, |Y k n ω| ≤ 2)
    (hmgf : ∀ k n t, μ[fun ω => Real.exp (t * Y k n ω) | ℱ n] ≤ᵐ[μ]
      fun _ => Real.exp (t ^ 2 / 2))
    (hT : 0 < T) {δ γ : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hg : 0 ≤ γ) :
    μ.real {ω | ∃ (k : ι) (u n : ℕ), u+n ≤ T ∧ 0 < n ∧
      γ * Real.sqrt (2 * (n:ℝ) * Real.log ((Fintype.card ι * (T:ℝ) * (T+1)/2) / δ)) <
      γ * intervalSum (Y k) u n ω} ≤ δ := by
  rw [← count]
  let L := Real.log ((Fintype.card (Index ι T) : ℝ) / δ)
  haveI : Nonempty (Index ι T) := ⟨Classical.arbitrary ι, ⟨0,hT⟩, ⟨0,by simp⟩⟩
  have hc : 1 ≤ (Fintype.card (Index ι T) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hL : 0 < L := failure_log_pos hc hd hd'
  let bad (i : Index ι T) : Set Ω :=
    {ω | Real.sqrt (2 * (((i.2.1.val+1-i.2.2.val : ℕ)):ℝ) * L) <
      intervalSum (Y i.1) i.2.2.val (i.2.1.val+1-i.2.2.val) ω}
  have ht (i : Index ι T) : μ.real (bad i) ≤ Real.exp (-L) := by
    have H := interval_hoeffding (μ := μ) (σ := 1) (hm i.1) (hb i.1)
      (by simpa using hmgf i.1) (by norm_num) i.2.2.val (i.2.1.val+1-i.2.2.val) hL
    simpa only [one_mul] using H
  refine le_trans (measureReal_mono ?_) ((finite_failure_union bad L ht).trans
    (failure_log_identity (by linarith : 0 < (Fintype.card (Index ι T) : ℝ)) hd).le)
  rintro ω ⟨k,u,n,hu,hn,h⟩
  refine ⟨(k, ⟨⟨u+n-1, by omega⟩, ⟨u, by simp; omega⟩⟩), ?_⟩
  change Real.sqrt (2 * ((u+n-1+1-u:ℕ):ℝ) * L) < intervalSum (Y k) u (u+n-1+1-u) ω
  rw [show u+n-1+1-u = n by omega]
  exact lt_of_mul_lt_mul_left h hg

open ExponentialExperts in
theorem Q3 {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E] (u n : ℕ) (w z : ℕ → E → ℝ)
    (x : ℕ → ℝ) (eta : ℝ) (heta : 0 < eta) (e : E) (hp : ∀ i, 0 < w u i)
    (hup : ∀ t < n, ∀ i, w (u+t+1) i = step (w (u+t)) (z (u+t)) i)
    (hz : ∀ t < n, z (u+t) e = eta * x (u+t)) :
    (∑ t ∈ range n, x (u+t)) ≤
      (Real.log (1 / beta (w u) e) + ∑ t ∈ range n, increment (w (u+t)) (z (u+t))) / eta :=
  segment_regret n (fun t => w (u+t)) (fun t => z (u+t)) (fun t => x (u+t))
    (fun t => x (u+t)) eta heta e hp hup hz (fun _ _ => le_rfl)


variable [DecidableEq ι]
def envPath (env : ι → ℕ → ℕ → ℝ) (T : ℕ) (path : ℕ → ι) :=
    ∑ j ∈ (SwitchingRuns.partition path T).labels,
      env (SwitchingRuns.label path T j) (runStart path T j) (runLength path T j)

def track (T : ℕ) (path : ℕ → ι) :=
  Real.sqrt ((T : ℝ) * ((switchCount T path + 1 : ℕ) : ℝ))

def Tail (T : ℕ) (f : ι → ℕ → ℝ) (U : ℝ) : Prop :=
  ∀ k u n, u+n ≤ T → 0 < n → (∑ i ∈ range n, f k (u+i)) ≤ U * Real.sqrt (n:ℝ)

omit [DecidableEq ι] in
theorem tail_add {f g : ι → ℕ → ℝ} {U V : ℝ} (h : Tail T f U) (h' : Tail T g V) :
    Tail T (fun k t => f k t + g k t) (U+V) := by
  intro k u n hu hn
  rw [sum_add_distrib, add_mul]
  exact add_le_add (h k u n hu hn) (h' k u n hu hn)

variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
theorem tracking (hT : 0 < T) (loss x : ℕ → ι → ℝ) (noise : ι → ℕ → ℝ)
    (priv : ℕ → ℝ) (env : ι → ℕ → ℕ → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (step : ∀ t < T, ∀ k, loss t k ≤ x t k + noise k t + priv t)
    (expBound : ∀ k u n, u+n ≤ T → 0 < n → (∑ i ∈ range n, x (u+i) k) ≤ env k u n)
    (tail : Tail T noise U) (path : ℕ → ι) :
    (∑ t ∈ range T, loss t (path t)) ≤
      envPath env T path + U * track T path + ∑ t ∈ range T, priv t := by
  let P := SwitchingRuns.partition path T
  have localBound (j : ℕ) (hj : j ∈ P.labels) :
      (∑ t ∈ P.block j, loss t (path t)) ≤
        env (SwitchingRuns.label path T j) (runStart path T j) (runLength path T j) +
        U * Real.sqrt ((P.block j).card : ℝ) + ∑ t ∈ P.block j, priv t := by
    obtain ⟨hblock, hu, hn⟩ := maximal_run_geometry path T j hj
    change P.block j = _ at hblock
    let k := SwitchingRuns.label path T j
    calc
      _ ≤ ∑ t ∈ P.block j, (x t k + noise k t + priv t) := by
        apply sum_le_sum
        intro t ht
        rw [SwitchingRuns.block_constant path T j hj ht]
        exact step t (mem_range.mp (mem_filter.mp ht).1) k
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib]
        refine add_le_add_right ?_ _
        rw [hblock, Nat.card_Ico, Nat.add_sub_cancel_left, sum_Ico_eq_sum_range,
          sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact add_le_add (expBound k _ _ hu hn) (tail k _ _ hu hn)
  have hs := sum_le_sum localBound
  rw [P.sum_blocks] at hs
  simp only [sum_add_distrib, ← mul_sum] at hs
  rw [P.sum_blocks] at hs
  have hl := mul_le_mul_of_nonneg_left P.sum_sqrt_lengths_le hU
  rw [card_range, show P.labels.card = _ from maximal_run_card path T hT] at hl
  exact hs.trans (add_le_add_right (add_le_add_left hl _) _)

theorem Q4 (hT : 0 < T) (loss x : ℕ → ι → ℝ) (y quant : ι → ℕ → ℝ)
    (rad gap : ℕ → ℝ) (env : ι → ℕ → ℕ → ℝ) {X E : ℝ} (hU : 0 ≤ X + E)
    (step : ∀ t < T, ∀ k, loss t k ≤ x t k + y k t + quant k t + rad t + gap t)
    (hb : ∀ k u n, u+n ≤ T → 0 < n → (∑ i ∈ range n, x (u+i) k) ≤ env k u n)
    (hy : Tail T y X) (he : Tail T quant E) (path : ℕ → ι) :
    (∑ t ∈ range T, loss t (path t)) ≤
      envPath env T path + (X+E) * track T path + ∑ t ∈ range T, (rad t + gap t) :=
  tracking hT loss x _ (fun t => rad t + gap t) env _ hU
    (fun t ht k => by linarith [step t ht k]) hb (tail_add hy he) path

theorem Q5 (hT : 0 < T) (loss x : ℕ → ι → ℝ) (act y quant : ι → ℕ → ℝ)
    (pay gap : ℕ → ℝ) (env : ι → ℕ → ℕ → ℝ) {A X E : ℝ} (hU : 0 ≤ A + X + E)
    (step : ∀ t < T, ∀ k, loss t k ≤ x t k + y k t + act k t + quant k t + pay t + 2 * gap t)
    (hb : ∀ k u n, u+n ≤ T → 0 < n → (∑ i ∈ range n, x (u+i) k) ≤ env k u n)
    (ha : Tail T act A) (hy : Tail T y X) (he : Tail T quant E) (path : ℕ → ι) :
    (∑ t ∈ range T, loss t (path t)) ≤
      envPath env T path + (A+X+E) * track T path + (∑ t ∈ range T, pay t) +
        2 * ∑ t ∈ range T, gap t := by
  have h := tracking hT loss x _ (fun t => pay t + 2*gap t) env _ hU
    (fun t ht k => by linarith [step t ht k]) hb (tail_add (tail_add ha hy) he) path
  rw [sum_add_distrib, ← mul_sum, ← add_assoc] at h
  exact h

theorem simultaneous {α : Type*} (badX badB : Set Ω) (ok : Ω → α → Prop)
    {dx db : ℝ} (hx : μ.real badX ≤ dx) (hb : μ.real badB ≤ db)
    (proof : ∀ ω, ω ∉ badX → ω ∉ badB → ∀ a, ok ω a) :
    μ.real {ω | ∃ a, ¬ok ω a} ≤ dx + db := by
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le badX badB).trans (add_le_add hx hb))
  rintro ω ⟨a,ha⟩
  by_contra hw
  exact ha (proof ω (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h)) a)


open ExponentialCovers ExponentialExperts ExponentialSafeRate ExponentialRemainder

theorem envelope {E A : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (N u n : ℕ) (hn : 0 < n) (hwithin : u+n ≤ N)
    (active : ℕ → Finset E) (arm : E → A) (k : A)
    (w z x : ℕ → E → ℝ) (eta : E → ℝ) (r : ℕ → ℝ) (W g : ℝ)
    (heta : ∀ e, 0 < eta e) (hinit : ∀ e, 0 < w 0 e)
    (hupdate : ∀ t < N, ∀ e, w (t + 1) e = step (w t) (z t) e)
    (hlinear : ∀ t < N, ∀ e ∈ active t, z t e = eta e * x t e)
    (hgap : ∀ t < N, ∀ e ∈ active t, arm e = k → r t = x t e)
    (hspan : ∀ t ∈ Ico u (u + n), r t ≤ 2 * (W+g))
    (root : E) (hroot : ∀ t < N, root ∈ active t) (hlabel : arm root = k) :
    (∑ t ∈ Ico u (u+n), r t) ≤
      sInf (Set.range (fun C : Cover N active arm k (Ico u (u + n)) => C.totalCost w z eta)) :=
  (le_min_iff.mp (interval_envelope N u n hn hwithin active arm k w z x eta r (W+g)
    heta hinit hupdate hlinear (fun t ht e he hk => (hgap t ht e he hk).le) hspan
    root hroot hlabel)).2

theorem global_cover {E A : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {N : ℕ} {active : ℕ → Finset E} {arm : E → A} {k : A} {H : Finset ℕ}
    (C : Cover N active arm k H) (W g : ℝ) (hN : 0 < N) (hB : 0 < W+g)
    (eta : E → ℝ) (w x : ℕ → E → ℝ)
    (hlower : ∀ i, rateLower N (2*(W+g)) ≤ eta i)
    (hupper : ∀ i, eta i ≤ rateUpper N (2*(W+g)))
    (hinitial : ∀ i, w 0 i = 1 / (Fintype.card E : ℝ))
    (hupdate : ∀ t < N, ∀ i,
      w (t + 1) i = step (w t) (sleepingExponent (active t) eta (x t)) i)
    (hzero : ∀ t < N, (∑ i, w t i * sleepingExponent (active t) eta (x t) i) = 0)
    (hspan : ∀ t < N, ∀ i ∈ active t, |x t i| ≤ 2*(W+g))
    (hunborn : ∀ j ∈ C.partition.labels, ∀ t < C.start j, C.expert j ∉ active t) :
    C.totalCost w (fun t => sleepingExponent (active t) eta (x t)) eta ≤
      4*(W+g)*(C.partition.labels.card : ℝ)*Real.sqrt (N:ℝ)*
        (Real.log (Fintype.card E : ℝ) + kappa 1) := by
  refine le_trans (ExponentialSafeCover.cover_cost_le C (2*(W+g)) hN (by positivity)
    eta w x hlower hupper hinitial hupdate hzero hspan hunborn) ?_
  exact le_of_eq (by ring)

theorem second_order {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    (n : ℕ) (η : E → ℝ) (w x : ℕ → E → ℝ) (W g : ℝ)
    (hw : ∀ i, 0 < w 0 i) (h0 : ∑ i, w 0 i = 1)
    (update : ∀ t<n, ∀ i, w (t+1) i = w t i * ExponentialCorrection.step (η i * x t i))
    (small : ∀ t<n, ∀ i, |x t i| ≤ 2*(W+g))
    (rate : ∀ i, 0 ≤ η i ∧ η i * (4*(W+g)) ≤ 1)
    (hz : ∀ t<n, ∑ i, w t i*(η i * x t i) = 0) (e : E) :
    (∑ i, w n i) ≤ 1 ∧
    Real.log (w 0 e) + η e * (∑ t ∈ range n, x t e) -
      η e ^ 2 * (∑ t ∈ range n, x t e ^ 2) ≤ 0 := by
  refine ExponentialCorrection.corrected_budget n η w x hw h0 update ?_ hz e
  intro t ht i
  rw [abs_mul, abs_of_nonneg (rate i).1]
  nlinarith [mul_le_mul_of_nonneg_left (small t ht i) (rate i).1, (rate i).2]


section Physical
variable {R M D : ℝ} {θ : ι → ℝ} (m : CNDProbability.M1Model ℱ μ θ R M D)
  (a : ℕ → ι → Ω → ℝ) (r : ℕ → ι → ι → Ω → ℝ)

def noiseScale (T : ℕ) (K : ℕ) (D de : ℝ) :=
  2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/de))
def xScale (T : ℕ) (K : ℕ) (g dx : ℝ) :=
  g*Real.sqrt (2*Real.log (((K:ℝ)*(T:ℝ)*(T+1)/2)/dx))

omit [MeasurableSingletonClass ι] [DecidableEq ι] [MeasurableSpace ι] in
theorem action_failure (Y : ι → ℕ → Ω → ℝ)
    (hm : ∀ k n, Measurable[ℱ (n + 1)] (Y k n))
    (hb : ∀ k n ω, |Y k n ω| ≤ 2)
    (hmgf : ∀ k n t, μ[fun ω => Real.exp (t * Y k n ω) | ℱ n] ≤ᵐ[μ]
      fun _ => Real.exp (t ^ 2 / 2))
    (hT : 0 < T) {dx g : ℝ} (hd : 0 < dx) (hd' : dx < 1) (hg : 0 ≤ g) :
    μ.real {ω | ¬ Tail T (fun k t => g*Y k t ω) (xScale T (Fintype.card ι) g dx)} ≤ dx := by
  refine le_trans (measureReal_mono ?_) (Q2 Y hm hb hmgf hT hd hd' hg)
  intro ω hw
  by_contra hc
  apply hw
  intro k u n hu hn
  rw [← mul_sum]
  have h := le_of_not_gt fun hx => hc ⟨k,u,n,hu,hn,hx⟩
  unfold xScale
  rw [show ∀ z : ℝ, 2*(n:ℝ)*z = (n:ℝ)*(2*z) from fun z => by ring,
    Real.sqrt_mul (Nat.cast_nonneg n)] at h
  exact h.trans_eq (by ring)

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [Nonempty ι] [IsProbabilityMeasure μ] m₀ in
theorem noise_bad (Z : ι → ℕ → Ω → ℝ) (C L : ℝ) :
    {ω | ¬ Tail T (fun k t => Z k t ω) (C * Real.sqrt (2*L))} ⊆
      {ω | ∃ k u n, u+n ≤ T ∧ 0<n ∧ C * Real.sqrt (2*(n:ℝ)*L) < intervalSum (Z k) u n ω} := by
  intro ω hw
  by_contra hc
  apply hw
  intro k u n hu hn
  have h := le_of_not_gt fun hx => hc ⟨k,u,n,hu,hn,hx⟩
  rw [show 2*(n:ℝ)*L = (n:ℝ)*(2*L) by ring,Real.sqrt_mul (Nat.cast_nonneg n)] at h
  exact h.trans_eq (by ring)

variable (Y : ι → ℕ → Ω → ℝ) (x : ℕ → ι → Ω → ℝ) (env : Ω → ι → ℕ → ℕ → ℝ)
  {g dx de : ℝ}
  (hT : 0<T) (hg : 0 ≤ g) (hD : 0 ≤ D) (he : 0 < de) (he' : de < 1)
  (hx : μ.real {ω | ¬ Tail T (fun k t => g*Y k t ω) (xScale T (Fintype.card ι) g dx)} ≤ dx)
  (h1 : ∀ t<T, ∀ ω k, ExponentialPhysical.proxyRegret m a r k t ω ≤ x t k ω + g*Y k t ω)
  (hc : ∀ ω k u n, u+n ≤ T → 0<n → (∑ i ∈ range n, x (u+i) k ω) ≤ env ω k u n)
include hT hg hD he he' hx h1 hc

theorem Q4_physical :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, ((∑ i, m.p t i ω * ExponentialPhysical.physical m t i ω) -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      envPath (env ω) T path +
        (xScale T (Fintype.card ι) g dx + noiseScale T (Fintype.card ι) D de)*track T path +
        ∑ t ∈ range T, (predictableGamma m r t ω + ExponentialGap.gap (θ := θ) a r t ω))} ≤
        dx+de := by
  have hz := (measureReal_mono (noise_bad (T := T) (pseudoNoise m) (2*D)
    (Real.log ((Fintype.card ι:ℝ)*(T:ℝ)^2/de))) (μ := μ)).trans
      (pseudo_all_intervals_delta m T he he')
  refine simultaneous _ _ (fun ω path => _ ≤ _) hx hz ?_
  intro ω hy hz' path
  refine Q4 hT (fun t k => (∑ i, m.p t i ω * ExponentialPhysical.physical m t i ω) -
    ExponentialPhysical.physical m t k ω) (fun t k => x t k ω) (fun k t => g*Y k t ω)
    (fun k t => pseudoNoise m k t ω) (fun t => predictableGamma m r t ω)
    (fun t => ExponentialGap.gap (θ := θ) a r t ω) (env ω)
    (X := xScale T (Fintype.card ι) g dx) (E := noiseScale T (Fintype.card ι) D de)
    (by unfold xScale noiseScale; positivity) ?_ (hc ω) (not_not.mp hy) (not_not.mp hz') path
  intro t ht k
  linarith only [PseudoExp.bounded_step m a r t ω k, h1 t ht ω k]

theorem Q5_physical {W da : ℝ} (hW : 0 ≤ W) (ha : 0 < da) (ha' : da < 1)
    (hlm : ∀ n i, Measurable[m.encoded n] (ExponentialPhysical.loss m a r n i))
    (hspan : ∀ n ω i j, 0 < m.p n i ω → 0 < m.p n j ω →
      |ExponentialPhysical.loss m a r n i ω - ExponentialPhysical.loss m a r n j ω| ≤ 2*W) :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, (ExponentialPhysical.physical m t (m.action t ω) ω -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      envPath (env ω) T path +
        (W*Real.sqrt (2*Real.log ((T:ℝ)^2/da)) + xScale T (Fintype.card ι) g dx +
          noiseScale T (Fintype.card ι) D de)*track T path +
        (∑ t ∈ range T, ExponentialPhysical.payment m r t ω) +
        2 * ∑ t ∈ range T, ExponentialGap.gap (θ := θ) a r t ω)} ≤ dx+(da+de) := by
  have hz := (measureReal_mono (noise_bad (T := T) (encodingDifference m) (2*D)
    (Real.log ((Fintype.card ι:ℝ)*(T:ℝ)^2/de))) (μ := μ)).trans
      (encoding_all_intervals_delta m T he he')
  let act := actualPublicResidual m (ExponentialPhysical.loss m a r)
  let L := Real.log ((T:ℝ)^2/da)
  have hact : μ.real {ω | ¬ Tail T (fun (_ : ι) t => act t ω) (W*Real.sqrt (2*L))} ≤ da := by
    refine le_trans (measureReal_mono (noise_bad (fun _ : ι => act) W L))
      (le_trans (measureReal_mono ?_) (public_all_intervals_delta m
        (ExponentialPhysical.loss m a r) hW hlm hspan T ha ha'))
    rintro ω ⟨k,hk⟩
    exact hk
  have haez := (measureReal_union_le (μ := μ) _ _).trans (add_le_add hact hz)
  refine simultaneous _ _ (fun ω path => _ ≤ _) hx haez ?_
  intro ω hy hu path
  refine Q5 hT (fun t k => ExponentialPhysical.physical m t (m.action t ω) ω -
    ExponentialPhysical.physical m t k ω) (fun t k => x t k ω) (fun _ t => act t ω)
    (fun k t => g*Y k t ω) (fun k t => encodingDifference m k t ω)
    (fun t => ExponentialPhysical.payment m r t ω)
    (fun t => ExponentialGap.gap (θ := θ) a r t ω) (env ω)
    (A := W*Real.sqrt (2*L)) (X := xScale T (Fintype.card ι) g dx)
    (E := noiseScale T (Fintype.card ι) D de)
    (by unfold xScale noiseScale; positivity) ?_ (hc ω)
    (not_not.mp fun h => hu (Or.inl h)) (not_not.mp hy)
    (not_not.mp fun h => hu (Or.inr h)) path
  intro t ht k
  unfold act
  linarith only [ExponentialGap.physical_step_le_with_gap m a r t ω k, h1 t ht ω k]

end Physical

open CNDProd
/-- The comparator is the transported expert cost, not the untransported
corrected loss. No support domination is required of the latter. -/
theorem dyadic {d K : ℕ} {W g : ℝ} (hK : 2 ≤ K) (hW : 0 < W+g)
    (hT : T ≤ 2 ^ d) (advice : ℕ → TreeExpert d K → Fin K → ℝ) (loss : ℕ → Fin K → ℝ)
    (hpair : ∀ t < T, ∀ i ∈ treeActive d K t, ∀ j ∈ treeActive d K t,
      |Part2.Prod.adviceLoss (advice t) (loss t) i - Part2.Prod.adviceLoss (advice t) (loss t) j| ≤ 2 * (W+g))
    (x : ℕ → Fin K → ℝ)
    (hx : ∀ t < T, ∀ e ∈ treeActive d K t,
      x t e.2 = correctedTreePlayed d K (W+g) advice loss t -
        Part2.Prod.adviceLoss (advice t) (loss t) e)
    (u v : ℕ) (huv : u ≤ v) (hv : v ≤ T) (k : Fin K) :
    (∑ t ∈ Ico u v, x t k) ≤
      32 * (W+g) * Real.sqrt (((v - u : ℕ) : ℝ) * logExperts d K) := by
  have h := dyadic_interval_bound d 0 u v (Nat.zero_le _) huv (by omega)
    (fun t => x t k) (4 * (W+g) * Real.sqrt (logExperts d K)) (by positivity) (by
      intro J hJ hStart hEnd
      refine le_trans (sum_le_sum ?_) (correctedTree_block_bound hK hW hT advice loss hpair
        J hJ (by omega) k)
      intro t ht
      have ht' := mem_Ico.mp ht
      exact (hx t (by omega) (⟨J,hJ⟩,k) (by simp [treeActive, ht'.1, ht'.2])).le)
  rw [Real.sqrt_mul (Nat.cast_nonneg (v - u))]
  nlinarith

theorem depth_rate (hT : 0<T) (loss x : ℕ → ι → ℝ) (y quant : ι → ℕ → ℝ)
    (rad : ℕ → ℝ) {X E W g A Q : ℝ} (hw : 0 ≤ W+g) (hU : 0 ≤ X+E)
    (step : ∀ t < T, ∀ k, loss t k ≤ x t k + y k t + quant k t + rad t)
    (hb : ∀ k u n, u+n ≤ T → 0 < n →
      (∑ i ∈ range n, x (u+i) k) ≤ 32*(W+g)*Real.sqrt ((n:ℝ)*A))
    (hy : Tail T y X) (he : Tail T quant E) (hr : (∑ t ∈ range T, rad t) ≤ Q)
    (path : ℕ → ι) :
    (∑ t ∈ range T, loss t (path t)) ≤
      (32*(W+g)*Real.sqrt A+X+E) * track T path + Q := by
  have ht : Tail T (fun k t => x t k) (32*(W+g)*Real.sqrt A) := by
    intro k u n hu hn
    refine (hb k u n hu hn).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    ring
  have h := tracking hT loss (fun _ _ => 0) _ rad (fun _ _ _ => 0) _
    (by have := Real.sqrt_nonneg A; nlinarith : 0 ≤ 32*(W+g)*Real.sqrt A+X+E)
    (fun t ht k => by simpa using step t ht k) (by simp)
    (tail_add (tail_add ht hy) he) path
  simp only [envPath, sum_const_zero, zero_add] at h
  exact h.trans (add_le_add_left hr _)

theorem global_rate (hT : 0<T) (W g B N : ℝ) (path : ℕ → ι)
    (env : ι → ℕ → ℕ → ℝ)
    (hb : ∀ k u n, u+n ≤ T → 0<n → env k u n ≤ 4*(W+g)*N*Real.sqrt (T:ℝ)*B) :
    envPath env T path ≤
      4*(W+g)*((switchCount T path+1:ℕ):ℝ)*N*Real.sqrt (T:ℝ)*B := by
  unfold envPath
  calc
    _ ≤ ∑ _j ∈ (SwitchingRuns.partition path T).labels, 4*(W+g)*N*Real.sqrt (T:ℝ)*B := by
      apply sum_le_sum
      intro j hj
      obtain ⟨_,hu,hn⟩ := maximal_run_geometry path T j hj
      exact hb _ _ _ hu hn
    _ = _ := by rw [sum_const, nsmul_eq_mul, maximal_run_card path T hT]; ring

end Part2.QRegret
