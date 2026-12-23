import Part2.JointProof
noncomputable section
open Finset Real MeasureTheory Filter
open scoped NNReal
namespace Part2.JointECND
open CNDPayment QRegret
set_option maxHeartbeats 4000000
variable {Ω ι E : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {θ : ι → ℝ} {R M D W σ σe : ℝ} {T : ℕ}

section M1
variable (m : CNDProbability.M1Model ℱ μ θ R M D)
  (a : ℕ → ι → Ω → ℝ) (r : ℕ → ι → ι → Ω → ℝ) (b : Ω → Bank E ι)

/-- The corrected score is computed on M's rows, while the price uses the original
    surrogate. No interval inequality is included as a field. -/
structure Matches (Y : ι → ℕ → Ω → ℝ) (g : ℝ) : Prop where
  rows : ∀ t ω k, ∃ row : ι → ℝ,
    let p := fun j => m.p t j ω
    let l := fun j => ExponentialPhysical.loss m a r t j ω
    let X := fun j => (if j = m.action t ω then 1 else 0) - p j
    let v := fun j => p j - row j
    score row l - l k ≤ (b ω).charge t ∧
    Y k t ω = score v X ∧
    (b ω).score t k = score v (fun j => l j - g * X j)

omit [Nonempty ι] [MeasurableSingletonClass ι] [Fintype E] [IsProbabilityMeasure μ] in
theorem Q1_new {g : ℝ} {Y : ι → ℕ → Ω → ℝ} (h : Matches m a r b Y g)
    (t : ℕ) (ω : Ω) (k : ι) :
    ExponentialPhysical.proxyRegret m a r k t ω ≤ (b ω).adjusted t k + g*Y k t ω := by
  obtain ⟨row,hr,hy,hx⟩ := h.rows t ω k
  unfold Bank.adjusted
  rw [hx,hy,corrected_score]
  unfold ExponentialPhysical.proxyRegret
  simp only [score,sub_mul,sum_sub_distrib] at hr ⊢
  linarith

def Plain : Prop := ∀ t ω k, ∃ row : ι → ℝ,
    let p := fun j => m.p t j ω
    let l := fun j => ExponentialPhysical.loss m a r t j ω
    score row l - l k ≤ (b ω).charge t ∧
    (b ω).score t k = score p l - score row l

omit [Nonempty ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
theorem plain_cap (h : Plain m a r b) (ω : Ω) (k : ι) (u n : ℕ) :
    ∑ i ∈ range n, ExponentialPhysical.proxyRegret m a r k (u+i) ω ≤
      (b ω).envelope k u n := by
  refine le_trans (sum_le_sum ?_) ((b ω).bound k u n)
  intro i _
  obtain ⟨row,hc,hs⟩ := h (u+i) ω k
  unfold Bank.adjusted
  rw [hs]
  unfold ExponentialPhysical.proxyRegret
  simp only [score] at hc ⊢
  linarith

variable {da de dx g : ℝ}

theorem Theorem2_A4 (h : Plain m a r b) (hW : 0 ≤ W)
    (ha : ∀ t i, Measurable[ℱ t] (a t i))
    (hr : ∀ t i j, Measurable[ℱ t] (r t i j))
    (hs : ∀ t ω i j, 0 < m.p t i ω → 0 < m.p t j ω →
      |ExponentialPhysical.loss m a r t i ω - ExponentialPhysical.loss m a r t j ω| ≤ 4*W)
    (T : ℕ) (ha0 : 0 < da) (ha1 : da < 1) (he0 : 0 < de) (he1 : de < 1) :
    μ.real {ω | ∃ k : ι, ∃ u n : ℕ, u+n ≤ T ∧ 0 < n ∧
      (b ω).envelope k u n + 2*W*sqrt (2*n*log ((T:ℝ)^2/da)) +
        2*D*sqrt (2*n*log ((Fintype.card ι:ℝ)*T^2/de)) +
        intervalSum (ExponentialPhysical.payment m r) u n ω +
        2*intervalSum (ExponentialGap.gap (θ:=θ) a r) u n ω <
      ∑ i ∈ range n, (ExponentialPhysical.physical m (u+i) (m.action (u+i) ω) ω -
        ExponentialPhysical.physical m (u+i) k ω)} ≤ da + de := by
  have A := public_all_intervals_delta m (ExponentialPhysical.loss m a r)
    (show 0 ≤ 2*W by positivity) (ExponentialPhysical.loss_measurable m a r ha hr)
    (by intro t ω i j hi hj; linarith [hs t ω i j hi hj]) T ha0 ha1
  have B := encoding_all_intervals_delta m T he0 he1
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add A B))
  rintro ω ⟨k,u,n,hu,hn,hbad⟩
  by_contra hnot
  have aa := le_of_not_gt fun ht => hnot (.inl ⟨u,n,hu,hn,ht⟩)
  have bb := le_of_not_gt fun ht => hnot (.inr ⟨k,u,n,hu,hn,ht⟩)
  have pp := plain_cap m a r b h ω k u n
  have st := sum_le_sum (s := range n) (fun i _ =>
    ExponentialGap.physical_step_le_with_gap m a r (u+i) ω k)
  simp only [sum_add_distrib, ← mul_sum] at st
  unfold intervalSum at aa bb hbad
  linarith only [aa,bb,pp,st,hbad]

theorem E3 (h : Plain m a r b) (hT : 0<T) (hd : 0 ≤ D)
    (he0 : 0 < de) (he1 : de < 1) :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, ((∑ i, m.p t i ω * ExponentialPhysical.physical m t i ω) -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      envPath (b ω).envelope T path + noiseScale T (Fintype.card ι) D de * track T path +
        ∑ t ∈ range T, (predictableGamma m r t ω + ExponentialGap.gap (θ := θ) a r t ω))} ≤ de := by
  have hz := (measureReal_mono (noise_bad (T := T) (pseudoNoise m) (2*D)
    (log ((Fintype.card ι:ℝ)*(T:ℝ)^2/de))) (μ := μ)).trans
      (pseudo_all_intervals_delta m T he0 he1)
  refine le_trans (measureReal_mono ?_) hz
  rintro ω ⟨path,hbad⟩ hnoise
  apply hbad
  exact tracking hT (fun t k => (∑ i, m.p t i ω * ExponentialPhysical.physical m t i ω) -
    ExponentialPhysical.physical m t k ω) (fun t k => ExponentialPhysical.proxyRegret m a r k t ω)
    (fun k t => pseudoNoise m k t ω)
    (fun t => predictableGamma m r t ω + ExponentialGap.gap (θ:=θ) a r t ω)
    (b ω).envelope _ (by positivity) (fun t _ k => PseudoExp.bounded_step m a r t ω k)
    (fun k u n _ _ => plain_cap m a r b h ω k u n) hnoise path

omit [Fintype E] in
theorem centered_action (v : ι → ℕ → ι → Ω → ℝ)
    (hv : ∀ k n i, Measurable[m.encoded n] (v k n i))
    (hs : ∀ k n i ω, |v k n i ω| ≤ 1) :
    (∀ k n, Measurable[ℱ (n + 1)] (actualPublicResidual m (v k) n)) ∧
    (∀ k n ω, |actualPublicResidual m (v k) n ω| ≤ 2) ∧
    (∀ k n t, μ[fun ω => exp (t * actualPublicResidual m (v k) n ω) | ℱ n] ≤ᵐ[μ]
      fun _ => exp (t ^ 2 / 2)) := by
  refine ⟨?_,?_,?_⟩
  · intro k n
    unfold actualPublicResidual
    have hi (i : ι) := (hv k n i).mono (m.encoded_le_next n) le_rfl
    apply Measurable.sub
    · exact PairConfidence.selected_measurable ((m.action_measurable n).mono (m.action_le_next n) le_rfl) hi
    · exact Finset.measurable_fun_sum _ (fun i _ =>
        ((m.p_measurable n i).mono (ℱ.mono (Nat.le_succ n)) le_rfl).mul (hi i))
  · intro k n ω
    unfold actualPublicResidual
    have hp : |∑ i, m.p n i ω * v k n i ω| ≤ 1 := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      calc
        _ ≤ ∑ i, m.p n i ω := by
          apply sum_le_sum
          intro i _
          rw [abs_mul,abs_of_nonneg (m.p_nonneg n ω i)]
          exact mul_le_of_le_one_right (m.p_nonneg n ω i) (hs _ _ _ _)
        _ = 1 := m.p_sum n ω
    exact (abs_sub _ _).trans (by linarith [hs k n (m.action n ω) ω])
  · intro k n t
    have hd := (publicResidual_conditional_mgf m (v k) (show (0:ℝ) ≤ 1 by norm_num)
      (hv k) (by intro i ω j l _ _; exact (abs_sub _ _).trans (by linarith [hs k i j ω, hs k i l ω])) n t).2
    have hEq : (fun ω => exp (t * actualPublicResidual m (v k) n ω)) =ᵐ[μ]
        fun ω => exp (t * publicResidual m (v k) n ω) := by
      filter_upwards [publicResidual_eq_actual m (v k) n] with ω hω
      rw [hω];rfl
    exact (condExp_congr_ae hEq).le.trans (by simpa using hd)

variable (Y : ι → ℕ → Ω → ℝ) (h : Matches m a r b Y g)
  (v : ι → ℕ → ι → Ω → ℝ)
  (hv : ∀ k n i, Measurable[m.encoded n] (v k n i))
  (hs : ∀ k n i ω, |v k n i ω| ≤ 1)
  (hy : Y = fun k => actualPublicResidual m (v k))
  (hT : 0<T) (hg : 0 ≤ g) (hD : 0 ≤ D) (he : 0 < de) (he' : de < 1)
  (hx : 0 < dx) (hx' : dx < 1)
include h hv hs hy hT hg hD he he' hx hx'

theorem Q4_joint :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, ((∑ i, m.p t i ω * ExponentialPhysical.physical m t i ω) -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      envPath (b ω).envelope T path +
        (xScale T (Fintype.card ι) g dx + noiseScale T (Fintype.card ι) D de)*track T path +
        ∑ t ∈ range T, (predictableGamma m r t ω + ExponentialGap.gap (θ := θ) a r t ω))} ≤
        dx+de := by
  have ⟨hm,hb,hmgf⟩ := centered_action m v hv hs
  subst Y
  exact Q4_physical m a r (fun k => actualPublicResidual m (v k)) (fun t k ω => (b ω).adjusted t k) (fun ω => (b ω).envelope)
    hT hg hD he he' (action_failure _ hm hb hmgf hT hx hx' hg)
    (fun t _ ω k => Q1_new m a r b h t ω k) (fun ω k u n _ _ => (b ω).bound k u n)

theorem Q5_joint (hW : 0 ≤ W) (ha : 0 < da) (ha' : da < 1)
    (hlm : ∀ n i, Measurable[m.encoded n] (ExponentialPhysical.loss m a r n i))
    (hspan : ∀ n ω i j, 0 < m.p n i ω → 0 < m.p n j ω →
      |ExponentialPhysical.loss m a r n i ω - ExponentialPhysical.loss m a r n j ω| ≤ 4*W) :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, (ExponentialPhysical.physical m t (m.action t ω) ω -
        ExponentialPhysical.physical m t (path t) ω)) ≤
      envPath (b ω).envelope T path +
        (2*W*sqrt (2*log ((T:ℝ)^2/da)) + xScale T (Fintype.card ι) g dx +
          noiseScale T (Fintype.card ι) D de)*track T path +
        (∑ t ∈ range T, ExponentialPhysical.payment m r t ω) +
        2 * ∑ t ∈ range T, ExponentialGap.gap (θ := θ) a r t ω)} ≤ dx+(da+de) := by
  have ⟨hm,hb,hmgf⟩ := centered_action m v hv hs
  subst Y
  exact Q5_physical m a r (fun k => actualPublicResidual m (v k)) (fun t k ω => (b ω).adjusted t k) (fun ω => (b ω).envelope)
    hT hg hD he he' (action_failure _ hm hb hmgf hT hx hx' hg)
    (fun t _ ω k => Q1_new m a r b h t ω k) (fun ω k u n _ _ => (b ω).bound k u n)
    (by positivity) ha ha' hlm (by intro n ω i j hi hj;linarith [hspan n ω i j hi hj])
end M1

section SG
variable (m : CNDProbability.SGModel ℱ μ θ R M D σ σe)
  (a : ℕ → ι → Ω → ℝ) (r : ℕ → ι → ι → Ω → ℝ) (b : Ω → Bank E ι)
  {da de : ℝ} (ν : ℝ≥0) (hν : (ν:ℝ)^2=σ^2+σe^2)
theorem sg_step (t : ℕ) (ω : Ω) (k : ι) :
    ExponentialSGPhysical.physical m t (m.action t ω) ω -
      ExponentialSGPhysical.physical m t k ω ≤
    ExponentialPhysical.proxyRegret m.toM1Model a r k t ω +
      actualPublicResidual m.toM1Model (ExponentialPhysical.loss m.toM1Model a r) t ω +
      ExponentialPhysical.payment m.toM1Model r t ω + CNDSGMain.noiseDifference m k t ω +
      2 * ExponentialGap.gap (θ := θ) a r t ω := by
  have hh := ExponentialGap.physical_step_le_with_gap m.toM1Model a r t ω k
  unfold ExponentialSGPhysical.physical CNDSGMain.noiseDifference
    CNDProbability.SGModel.combinedNoise
  unfold encodingDifference at hh
  linarith
include hν
theorem A4_SG (h : Plain m.toM1Model a r b) (hW : 0 ≤ W)
    (ha : ∀ t i, Measurable[ℱ t] (a t i))
    (hr : ∀ t i j, Measurable[ℱ t] (r t i j))
    (hs : ∀ t ω i j, 0 < m.p t i ω → 0 < m.p t j ω →
      |ExponentialPhysical.loss m.toM1Model a r t i ω - ExponentialPhysical.loss m.toM1Model a r t j ω| ≤ 4*W)
    (T : ℕ) (ha0 : 0 < da) (ha1 : da < 1) (he0 : 0 < de) (he1 : de < 1) :
    μ.real {ω | ∃ k : ι, ∃ u n : ℕ, u+n ≤ T ∧ 0 < n ∧
      (b ω).envelope k u n + 2*W*sqrt (2*n*log ((T:ℝ)^2/da)) +
        2*(ν:ℝ)*sqrt (2*n*log ((Fintype.card ι:ℝ)*T^2/de)) +
        intervalSum (ExponentialPhysical.payment m.toM1Model r) u n ω +
        2*intervalSum (ExponentialGap.gap (θ:=θ) a r) u n ω <
      ∑ i ∈ range n, (ExponentialSGPhysical.physical m (u+i) (m.action (u+i) ω) ω -
        ExponentialSGPhysical.physical m (u+i) k ω)} ≤ da + de := by
  have A := public_all_intervals_delta m.toM1Model (ExponentialPhysical.loss m.toM1Model a r)
    (show 0 ≤ 2*W by positivity) (ExponentialPhysical.loss_measurable m.toM1Model a r ha hr)
    (by intro t ω i j hi hj; linarith [hs t ω i j hi hj]) T ha0 ha1
  have B := CNDSGMain.noise_all_intervals_delta m ν hν T he0 he1
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add A B))
  rintro ω ⟨k,u,n,hu,hn,hbad⟩
  by_contra hnot
  have aa := le_of_not_gt fun ht => hnot (.inl ⟨u,n,hu,hn,ht⟩)
  have bb := le_of_not_gt fun ht => hnot (.inr ⟨k,u,n,hu,hn,ht⟩)
  have pp := plain_cap m.toM1Model a r b h ω k u n
  have st := sum_le_sum (s := range n) (fun i _ =>
    sg_step m a r (u+i) ω k)
  simp only [sum_add_distrib, ← mul_sum] at st
  unfold intervalSum at aa bb hbad
  linarith only [aa,bb,pp,st,hbad]

theorem E3_SG (h : Plain m.toM1Model a r b) (hT : 0<T)
    (he0 : 0 < de) (he1 : de < 1) :
    μ.real {ω | ∃ path : ℕ → ι, ¬ (
      (∑ t ∈ range T, ((∑ i, m.p t i ω * ExponentialSGPhysical.physical m t i ω) -
        ExponentialSGPhysical.physical m t (path t) ω)) ≤
      envPath (b ω).envelope T path + noiseScale T (Fintype.card ι) (ν:ℝ) de * track T path +
        ∑ t ∈ range T, (predictableGamma m.toM1Model r t ω + ExponentialGap.gap (θ := θ) a r t ω))} ≤ de := by
  have hz := (measureReal_mono (noise_bad (T := T) (CNDSGMain.pseudoDifference m) (2*(ν:ℝ))
    (log ((Fintype.card ι:ℝ)*(T:ℝ)^2/de))) (μ := μ)).trans
      (CNDSGMain.pseudo_all_intervals_delta m ν hν T he0 he1)
  refine le_trans (measureReal_mono ?_) hz
  rintro ω ⟨path,hbad⟩ hnoise
  apply hbad
  exact tracking hT (fun t k => (∑ i, m.p t i ω * ExponentialSGPhysical.physical m t i ω) -
    ExponentialSGPhysical.physical m t k ω) (fun t k => ExponentialPhysical.proxyRegret m.toM1Model a r k t ω)
    (fun k t => CNDSGMain.pseudoDifference m k t ω)
    (fun t => predictableGamma m.toM1Model r t ω + ExponentialGap.gap (θ:=θ) a r t ω)
    (b ω).envelope _ (by positivity) (fun t _ k => PseudoExpSG.step m a r t ω k)
    (fun k u n _ _ => plain_cap m.toM1Model a r b h ω k u n) hnoise path


end SG
end Part2.JointECND
