import Part2.CorrectedTree
import staging.cnd20261024.process.ActualInvariants

/-! Adapted from CNDProcess, StatisticsTrace, InformationBridge and TreeAdapter.
The correction depends solely on the same observed excess. The V and S
coordinates are projected directly from the existing statistics update.
There is no use of the original correctedRun's probabilities or confidence event. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped BigOperators ProbabilityTheory

namespace Part2.CNDProcess

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

def correctedStep (o : DecisionMaps ι) (d : ExpertData ι E) (n : ℕ)
    (s : State ι E) (A : ι) (Y : ℝ) (b : Vec ι) : State ι E :=
  ((step o d n s A Y b).1,
   fun e ↦ if d.W = 0 then s.2 e else if d.active n e then
     s.2 e * ExponentialCorrection.step (d.eta e *
       (meanExpertLoss o d n s b - expertLoss o d n s b e))
     else s.2 e)

section MeasurableMaps
variable {Ω : Type*} [m : MeasurableSpace Ω] {s : Ω → State ι E}
  (hs : Measurable s) (o : DecisionMaps ι) (d : ExpertData ι E)

include hs

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem correctedStep_measurable (n : ℕ) {A : Ω → ι} (hA : Measurable A)
    {Y : Ω → ℝ} (hY : Measurable Y) {b : Ω → Vec ι} (hb : Measurable b) :
    Measurable (fun ω ↦ correctedStep o d n (s ω) (A ω) (Y ω) (b ω)) := by

  refine Measurable.prodMk (measurable_fst.comp (step_measurable hs o d n hA hY hb)) ?_
  apply measurable_pi_lambda
  intro e
  have hw := (measurable_pi_apply e).comp (measurable_snd.comp hs)
  have hz := ((meanExpertLoss_measurable hs o d n hb).sub
    (expertLoss_measurable hs o d n hb e)).const_mul (d.eta e)
  split_ifs
  · exact hw
  · exact hw.mul (hz.sub (hz.pow_const 2)).exp
  · exact hw

end MeasurableMaps

section Run
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def correctedRun (o : DecisionMaps ι) (d : ExpertData ι E) {ℱ : Filtration ℕ m₀} (f : Feedback (ι := ι) ℱ) :
    ℕ → Ω → State ι E
  | 0, _ => initialState
  | n + 1, ω => correctedStep o d n (correctedRun o d f n ω) (f.action n ω) (f.residual n ω) (f.broadcast n ω)

theorem correctedRun_measurable (o : DecisionMaps ι) (d : ExpertData ι E) {ℱ : Filtration ℕ m₀}
    (f : Feedback (ι := ι) ℱ) (n : ℕ) : Measurable[ℱ n] (correctedRun o d f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact correctedStep_measurable (m := ℱ (n + 1)) (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl) o d n
      (f.action_measurable n) (f.residual_measurable n) (f.broadcast_measurable n)

def correctedRunProbability (o : DecisionMaps ι) (d : ExpertData ι E) {ℱ : Filtration ℕ m₀}
    (f : Feedback (ι := ι) ℱ) (n : ℕ) (i : ι) (ω : Ω) : ℝ := probability o d n (correctedRun o d f n ω) i

theorem correctedRunProbability_measurable (o : DecisionMaps ι) (d : ExpertData ι E)
    {ℱ : Filtration ℕ m₀} (f : Feedback (ι := ι) ℱ) (n : ℕ) (i : ι) :
    Measurable[ℱ n] (correctedRunProbability o d f n i) :=
  (measurable_pi_apply i).comp (probability_measurable (m := ℱ n) (correctedRun_measurable o d f n) o d n)

theorem correctedRunProbability_simplex (o : DecisionMaps ι) (d : ExpertData ι E)
    {ℱ : Filtration ℕ m₀} (f : Feedback (ι := ι) ℱ) (n : ℕ) (ω : Ω) :
    (fun i ↦ correctedRunProbability o d f n i ω) ∈ CND.simplex := o.prox_simplex _

end Run

open CNDProd
theorem correctedStep_weights_eq_prod (o : DecisionMaps ι) (d : ExpertData ι E) (hW : d.W ≠ 0)
    (n : ℕ) (s : State ι E) (A : ι) (Y : ℝ) (b : Vec ι) :
    (correctedStep o d n s A Y b).2 =
      correctedWeightsStep (activeSet d n) d.eta s.2 (processAdvice o d n s) (processLoss o d n s b) := by
  funext e
  unfold correctedStep correctedWeightsStep Prod.excess
  simp only [hW, ↓reduceIte]
  rw [meanExpertLoss_eq_mixtureLoss, expertLoss_eq_adviceLoss]
  by_cases ha : d.active n e = true
  · simp [activeSet, ha, ExponentialCorrection.step]
  · simp [activeSet, ha, ExponentialCorrection.step]

variable {d K : ℕ} [MeasurableSpace (Fin K)] [MeasurableSingletonClass (Fin K)]
  {Ω : Type*} [m₀ : MeasurableSpace Ω] {ℱ : Filtration ℕ m₀}

theorem correctedRunWeights_eq_treeWeights (o : DecisionMaps (Fin K)) (W R : ℝ) (hW : W ≠ 0)
    (f : Feedback (ι := Fin K) ℱ) (ω : Ω) :
    (fun t ↦ (correctedRun o (treeData d K W R) f t ω).2) =
      correctedTreeWeights d K W
        (fun t ↦ processAdvice o (treeData d K W R) t (correctedRun o (treeData d K W R) f t ω))
        (fun t ↦ processLoss o (treeData d K W R) t (correctedRun o (treeData d K W R) f t ω)
          (f.broadcast t ω)) := by
  apply correctedEvolution_unique
  · funext e
    change (Fintype.card (TreeExpert d K) : ℝ)⁻¹ = 1 / (expertCount d K : ℝ)
    rw [card_tree_expert]
    exact (one_div _).symm
  · intro t
    change (correctedStep o (treeData d K W R) t _ _ _ _).2 = _
    rw [correctedStep_weights_eq_prod o _ hW, treeData_active]
    rfl

theorem correctedRunSuggestion_eq_tree_mixture (o : DecisionMaps (Fin K)) (W R : ℝ) (hW : W ≠ 0)
    (f : Feedback (ι := Fin K) ℱ) (ω : Ω) (t : ℕ) :
    suggestion (treeData d K W R) t (correctedRun o (treeData d K W R) f t ω) =
      Part2.Prod.mixture (treeActive d K t) (treeRate d K W)
        (correctedTreeWeights d K W
          (fun s ↦ processAdvice o (treeData d K W R) s (correctedRun o (treeData d K W R) f s ω))
          (fun s ↦ processLoss o (treeData d K W R) s (correctedRun o (treeData d K W R) f s ω)
            (f.broadcast s ω)) t)
        (pureAdvice (treeData d K W R)) := by
  rw [suggestion_eq_pure_mixture _ hW, treeData_active]
  have he := congrFun (correctedRunWeights_eq_treeWeights (d := d) o W R hW f ω) t
  rw [he]
  rfl

end Part2.CNDProcess
end

noncomputable section
open MeasureTheory Filter Finset
open scoped BigOperators ProbabilityTheory

namespace Part2.CNDProcess

variable {ι E Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype E] [DecidableEq E] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [m₀ : MeasurableSpace Ω] {ℱ : Filtration ℕ m₀}

def correctedRunV (o : DecisionMaps ι) (d : ExpertData ι E) (f : Feedback (ι := ι) ℱ)
    (n : ℕ) (i j : ι) (ω : Ω) : ℝ := (correctedRun o d f n ω).1.1 i j

def correctedRunS (o : DecisionMaps ι) (d : ExpertData ι E) (f : Feedback (ι := ι) ℱ)
    (n : ℕ) (i : ι) (ω : Ω) : ℝ := (correctedRun o d f n ω).1.2 i

theorem correctedRunV_succ (o : DecisionMaps ι) (d : ExpertData ι E) (f : Feedback (ι := ι) ℱ)
    (n : ℕ) (i j : ι) (ω : Ω) :
    correctedRunV o d f (n + 1) i j ω = if d.R = 0 then correctedRunV o d f n i j ω else
      correctedRunV o d f n i j ω + CNDPhysical.covariance (fun a ↦ correctedRunProbability o d f n a ω) i j := rfl

theorem correctedRunS_succ (o : DecisionMaps ι) (d : ExpertData ι E) (f : Feedback (ι := ι) ℱ)
    (n : ℕ) (i : ι) (ω : Ω) :
    correctedRunS o d f (n + 1) i ω = if d.R = 0 then correctedRunS o d f n i ω else
      correctedRunS o d f n i ω + ((if f.action n ω = i then 1 else 0) - correctedRunProbability o d f n i ω) * f.residual n ω := rfl

theorem correctedActual_information_identity (o : DecisionMaps ι) (d : ExpertData ι E)
    (f : Feedback (ι := ι) ℱ) (hR : d.R ≠ 0) (n : ℕ) (i j : ι) (ω : Ω) :
    correctedRunV o d f n i j ω = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ +
      ∑ t ∈ Finset.range n, CNDPhysical.covariance (fun a ↦ correctedRunProbability o d f t a ω) i j := by
  induction n with
  | zero => simp [correctedRunV, correctedRun, initialState]
  | succ n ih => rw [correctedRunV_succ, if_neg hR, ih, Finset.sum_range_succ]; ring

theorem correctedActual_statistic_identity (o : DecisionMaps ι) (d : ExpertData ι E)
    (f : Feedback (ι := ι) ℱ) (hR : d.R ≠ 0) (n : ℕ) (i : ι) (ω : Ω) :
    correctedRunS o d f n i ω = ∑ t ∈ Finset.range n,
      ((if f.action t ω = i then 1 else 0) - correctedRunProbability o d f t i ω) * f.residual t ω := by
  induction n with
  | zero => simp [correctedRunS, correctedRun, initialState]
  | succ n ih => rw [correctedRunS_succ, if_neg hR, ih, Finset.sum_range_succ]

theorem correctedRunS_sum_zero (o : DecisionMaps ι) (d : ExpertData ι E) (f : Feedback (ι := ι) ℱ)
    (n : ℕ) (ω : Ω) : (∑ i, correctedRunS o d f n i ω) = 0 := by
  induction n with
  | zero => simp [correctedRunS, correctedRun, initialState]
  | succ n ih =>
    simp_rw [correctedRunS_succ]
    by_cases hz : d.R = 0
    · simp only [hz, ↓reduceIte]
      exact ih
    · simp only [hz, ↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_sub_distrib, ih]
      have hp := (correctedRunProbability_simplex o d f n ω).2
      simp [hp]

theorem correctedRegularized_runV_eq_information (o : DecisionMaps ι) (d : ExpertData ι E)
    (f : Feedback (ι := ι) ℱ) (hR : d.R ≠ 0) (n : ℕ) (ω : Ω) :
    StatisticalMaps.regularized (fun i j ↦ correctedRunV o d f n i j ω) =
      CNDPhysical.information (fun t a ↦ correctedRunProbability o d f t a ω) n := by
  funext i j
  rw [StatisticalMaps.regularized, correctedActual_information_identity o d f hR]
  simp only [CNDPhysical.information, Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply]
  ring

theorem correctedComputed_inverse_eq_information (o : DecisionMaps ι) (d : ExpertData ι E)
    (f : Feedback (ι := ι) ℱ) (hR : d.R ≠ 0) (n : ℕ) (ω : Ω) :
    StatisticalMaps.totalInverse (fun i j ↦ correctedRunV o d f n i j ω) =
      CNDPhysical.inverseInformation (fun t a ↦ correctedRunProbability o d f t a ω) n := by
  unfold StatisticalMaps.totalInverse CNDPhysical.inverseInformation
  rw [correctedRegularized_runV_eq_information o d f hR]

theorem correctedComputed_resistance_eq_actual (o : DecisionMaps ι) (d : ExpertData ι E)
    (f : Feedback (ι := ι) ℱ) (hR : d.R ≠ 0) (n : ℕ) (ω : Ω) :
    StatisticalMaps.resistance (fun i j ↦ correctedRunV o d f n i j ω) =
      CNDPhysical.resistance (fun t a ↦ correctedRunProbability o d f t a ω) n := by
  unfold StatisticalMaps.resistance CNDPhysical.resistance
  rw [correctedComputed_inverse_eq_information o d f hR]
  rfl

theorem correctedComputed_radius_eq_actual (o : DecisionMaps ι) (d : ExpertData ι E)
    (f : Feedback (ι := ι) ℱ) (hR : d.R ≠ 0) (n : ℕ) (ω : Ω) (H L R : ℝ) :
    StatisticalMaps.rawRadius H L R (correctedRun o d f n ω).1 =
      CNDPhysical.actualSaturatedRadius (fun t a ↦ correctedRunProbability o d f t a ω) n H L R := by
  funext i j
  unfold StatisticalMaps.rawRadius StatisticalMaps.rawPairRadius
    CNDPhysical.actualSaturatedRadius CNDPhysical.pairRadius
  change CNDPhysical.saturatedRadius R
    (2 * H * Real.sqrt (L * StatisticalMaps.resistance (fun i j ↦ correctedRunV o d f n i j ω) i j) +
      (4 * H * L + R * Fintype.card ι) * StatisticalMaps.resistance (fun i j ↦ correctedRunV o d f n i j ω) i j) = _
  rw [correctedComputed_resistance_eq_actual o d f hR]

theorem correctedEstimate_is_actual_inverse_statistic (o : DecisionMaps ι) (d : ExpertData ι E)
    (f : Feedback (ι := ι) ℱ) (hR : d.R ≠ 0) (n : ℕ) (ω : Ω) (i : ι) :
    StatisticalMaps.estimate (correctedRun o d f n ω).1 i =
      ∑ j, CNDPhysical.inverseInformation (fun t a ↦ correctedRunProbability o d f t a ω) n i j *
        correctedRunS o d f n j ω := by
  unfold StatisticalMaps.estimate StatisticalMaps.tangentInverse
  change (∑ j, (StatisticalMaps.totalInverse (fun i j ↦ correctedRunV o d f n i j ω) i j -
    (Fintype.card ι : ℝ)⁻¹) * correctedRunS o d f n j ω) = _
  rw [correctedComputed_inverse_eq_information o d f hR]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [correctedRunS_sum_zero]
  ring


end Part2.CNDProcess
end

noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators
namespace Part2.CNDProcess

variable {K : ℕ} [Nonempty (Fin K)] {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace (Fin K)] [MeasurableSingletonClass (Fin K)]
  [m₀ : MeasurableSpace Ω] {ℱ : Filtration ℕ m₀}

theorem correctedConcrete_radius_isCND (H L R W : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (d : ExpertData (Fin K) E) (hd : d.R = R)
    (f : Feedback (ι := Fin K) ℱ) (n : ℕ) (ω : Ω) :
    CND.IsCND (radius (concreteMaps H L R W hR hW) d
      (correctedRun (concreteMaps H L R W hR hW) d f n ω)) := by
  by_cases hz : d.R = 0
  · simp [radius, hz, CND.IsCND, CND.ConditionallyNegative, CND.quadratic]
  · rw [radius, if_neg hz]
    change CND.IsCND (StatisticalMaps.rawRadius H L R _)
    rw [correctedComputed_radius_eq_actual _ _ _ hz]
    exact CNDSaturation.actualSaturatedRadius_isCND _
      (fun t ↦ correctedRunProbability_simplex _ d f t ω) n H L R hH hL hR

theorem correctedConcrete_probability_eq_canonical (H L R W : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (d : ExpertData (Fin K) E) (hd : d.R = R)
    (f : Feedback (ι := Fin K) ℱ) (n : ℕ) (ω : Ω) :
    let o := concreteMaps (K := K) H L R W hR hW
    let s := correctedRun o d f n ω
    (fun i ↦ correctedRunProbability o d f n i ω) =
      CNDCausalChoice.canonicalProx (Fin K)
        ⟨((confidence o d s, radius o d s), (suggestion d n s, W)),
          correctedConcrete_radius_isCND H L R W hH hL hR hW d hd f n ω, hW⟩ := by
  dsimp only
  exact extendedProx_eq_canonical W hW _
    (correctedConcrete_radius_isCND H L R W hH hL hR hW d hd f n ω)

end Part2.CNDProcess
end

noncomputable section
open Finset MeasureTheory Set
open scoped BigOperators
namespace Part2.CNDProcess

variable {d K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀}


/-- Positivity follows from the update on every possible feedback history. -/
theorem correctedPositive (o : DecisionMaps (Fin K)) (W R : ℝ)
    (f : Feedback (ι := Fin K) ℱ) (ω : Ω) (n : ℕ) (e : CNDProd.TreeExpert d K) :
    0 < (correctedRun o (treeData d K W R) f n ω).2 e := by
  induction n with
  | zero =>
    haveI : Nonempty (CNDProd.TreeExpert d K) := ⟨e⟩
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := CNDProd.TreeExpert d K))
  | succ n ih =>
    rw [correctedRun]
    simp only [correctedStep]
    split_ifs
    · exact ih
    · exact mul_pos ih (Real.exp_pos _)
    · exact ih

theorem correctedActual_suggestion_simplex (hK : 2 ≤ K) (hT : T ≤ 2 ^ d)
    (H L R W : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 ≤ R) (hW : 0 < W)
    (f : Feedback (ι := Fin K) ℱ) (ω : Ω)
    (hb : ∀ t < T, ∀ i j, f.broadcast t ω j - f.broadcast t ω i ≤ W)
    {n : ℕ} (hn : n < T) :
    suggestion (treeData d K W R) n
      (correctedRun (concreteMaps H L R W hR hW.le) (treeData d K W R) f n ω) ∈ CND.simplex := by
  apply suggestion_simplex_of_positive _ (ne_of_gt hW) _ _
  · rw [treeData_active]
    exact CNDProd.tree_active_nonempty hK hT hn
  · exact CNDProd.tree_rates_pos hK hW
  · exact correctedPositive _ W R f ω n

theorem correctedActual_proxy_interval (hK : 2 ≤ K) (hT : T ≤ 2 ^ d)
    (H L R W : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 ≤ R) (hW : 0 < W)
    (f : Feedback (ι := Fin K) ℱ) (ω : Ω)
    (hb : ∀ t < T, ∀ i j, f.broadcast t ω j - f.broadcast t ω i ≤ W)
    (u v : ℕ) (huv : u ≤ v) (hv : v ≤ T) (k : Fin K) :
    let o := concreteMaps (K := K) H L R W hR hW.le
    let a := treeData d K W R
    (∑ t ∈ Ico u v,
      ((∑ j, correctedRunProbability o a f t j ω *
          processLoss o a t (correctedRun o a f t ω) (f.broadcast t ω) j) -
        processLoss o a t (correctedRun o a f t ω) (f.broadcast t ω) k)) ≤
      32 * W * Real.sqrt (((v - u : ℕ) : ℝ) * CNDProd.logExperts d K) := by
  let o := concreteMaps (K := K) H L R W hR hW.le
  let a := treeData d K W R
  let s := fun t ↦ correctedRun o a f t ω
  let θ := fun t ↦ confidence o a (s t)
  let r := fun t ↦ radius o a (s t)
  let q := fun t ↦ suggestion a t (s t)
  let p := fun t ↦ probability o a t (s t)
  let b := fun t ↦ f.broadcast t ω
  have hr (t : ℕ) (_ : t < T) : CND.IsCND (r t) :=
    correctedConcrete_radius_isCND H L R W hH hL hR hW.le a rfl f t ω
  have hq (t : ℕ) (ht : t < T) : q t ∈ stdSimplex ℝ (Fin K) :=
    correctedActual_suggestion_simplex hK hT H L R W hH hL hR hW f ω hb ht
  have hp (t : ℕ) (_ : t < T) : p t ∈ stdSimplex ℝ (Fin K) := correctedRunProbability_simplex o a f t ω
  have hm (t : ℕ) (ht : t < T) :
      IsMinOn (CNDMatrixProx.objective (θ t) (r t) (q t) W) (stdSimplex ℝ (Fin K)) (p t) :=
    extendedProx_minimizes W hW.le (θ t, (r t, q t)) (hr t ht)
  have hqr (t : ℕ) (_ : t < T) :
      q t = Part2.Prod.mixture (CNDProd.treeActive d K t) (CNDProd.treeRate d K W)
        (CNDProd.correctedTreeWeights d K W (CNDProd.numberedAdvice hK W θ r q p)
          (CNDProd.proxyLoss θ r p b) t) (CNDProd.pureAdvice (fun e : CNDProd.TreeExpert d K ↦ e.2)) := by
    exact correctedRunSuggestion_eq_tree_mixture o W R (ne_of_gt hW) f ω t
  exact CNDProd.correctedOriginal_proxy_interval hK hW hT θ r q p b hr hq hp hm hb hqr u v huv hv k

theorem correctedActual_zero_width_proxy_interval (H L R : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (f : Feedback (ι := Fin K) ℱ) (ω : Ω)
    (hb : ∀ t < T, ∀ i j, f.broadcast t ω j - f.broadcast t ω i ≤ 0)
    (u v : ℕ) (hv : v ≤ T) (k : Fin K) :
    let o := concreteMaps (K := K) H L R 0 hR le_rfl
    let a := treeData d K 0 R
    (∑ t ∈ Ico u v,
      ((∑ j, correctedRunProbability o a f t j ω *
          processLoss o a t (correctedRun o a f t ω) (f.broadcast t ω) j) -
        processLoss o a t (correctedRun o a f t ω) (f.broadcast t ω) k)) ≤ 0 := by
  let o := concreteMaps (K := K) H L R 0 hR le_rfl
  let a := treeData d K 0 R
  let s := fun t ↦ correctedRun o a f t ω
  let θ := fun t ↦ confidence o a (s t)
  let r := fun t ↦ radius o a (s t)
  let q := fun t ↦ suggestion a t (s t)
  let p := fun t ↦ probability o a t (s t)
  have hr (t : ℕ) (_ : t < T) : CND.IsCND (r t) :=
    correctedConcrete_radius_isCND H L R 0 hH hL hR le_rfl a rfl f t ω
  have hm (t : ℕ) (ht : t < T) :
      IsMinOn (CNDMatrixProx.objective (θ t) (r t) (q t) 0) (stdSimplex ℝ (Fin K)) (p t) :=
    extendedProx_minimizes 0 le_rfl (θ t, (r t, q t)) (hr t ht)
  exact CNDProd.zero_width_proxy_interval θ r q p (fun t ↦ f.broadcast t ω) hr
    (fun t _ ↦ correctedRunProbability_simplex o a f t ω) hm hb u v hv k

end Part2.CNDProcess
end
