import Part2.CorrectedProcess
import staging.cnd20261026.«fix-bounded-sg».BoundedFinal

/-! Specialize the finite-horizon bounded-model proofs to correctedRun.
The two probabilistic laws below are the only additional laws on PotentialInputs.
All generic M1 concentration results, geometric lemmas, paper confidence
constants and switching combinatorics are reused. In particular the private
confidence event is re-established with the probabilities from the new run. -/

noncomputable section
open MeasureTheory Filter Finset
open scoped BigOperators ProbabilityTheory
namespace Part2.CNDHorizon.Corrected
open CNDProcess
variable {ι E Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype E] [DecidableEq E] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [m₀ : MeasurableSpace Ω] {ℱ : Filtration ℕ m₀} {θ : ι → ℝ} {R M D : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ}

/-- Internal finite laws on deterministically completed measurable data. -/
structure Laws (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ θ R M D) (μ : Measure Ω) (T : ℕ) : Prop where
  strong_categorical : ∀ n < T, ∀ i,
    μ[PairConfidence.actionIndicator (h.action n) i | h.encoded n] =ᵐ[μ] correctedRunProbability o d h.feedback n i
  encoder_centered : ∀ n < T, ∀ i, μ[h.error n i | h.afterAction n] =ᵐ[μ] fun _ => 0

def primitive (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ θ R M D) : Primitive ℱ θ R M D where
  R_nonneg := h.R_nonneg
  M_nonneg := h.M_nonneg
  D_nonneg := h.D_nonneg
  theta_range := h.theta_range
  pre := h.pre
  afterAction := h.afterAction
  encoded := h.encoded
  past_le_pre := h.past_le_pre
  pre_le_action := fun _ => le_sup_left
  action_le_next := h.afterAction_le_next
  pre_le_encoded := fun _ => le_sup_left
  encoded_le_next := h.encoded_le_next
  p := correctedRunProbability o d h.feedback
  action := h.action
  publicCost := h.publicCost
  drift := h.drift
  error := h.error
  p_measurable := correctedRunProbability_measurable o d h.feedback
  p_nonneg := fun n ω i => (correctedRunProbability_simplex o d h.feedback n ω).1 i
  p_sum := fun n ω => (correctedRunProbability_simplex o d h.feedback n ω).2
  action_measurable := h.action_measurable_after
  public_measurable := h.public_measurable
  drift_measurable := h.drift_measurable
  drift_range := h.drift_range
  error_encoded := h.error_encoded
  error_bound := h.error_bound

def model (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ θ R M D) (hm : Laws o d h μ T) : CNDProbability.M1Model ℱ μ θ R M D :=
  (primitive o d h).stopped T root hm.strong_categorical hm.encoder_centered

@[simp] theorem model_p (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ θ R M D) (hm : Laws o d h μ T) {n : ℕ} (hn : n<T) :
    (model o d h hm).p n=correctedRunProbability o d h.feedback n := by
  funext i ω; simp only [model, Primitive.stopped, primitive, stopP, if_pos hn]

@[simp] theorem model_action (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ θ R M D) (hm : Laws o d h μ T) {n : ℕ} (hn : n<T) :
    (model o d h hm).action n=h.action n := by
  simp only [model, Primitive.stopped, primitive, stop, if_pos hn]

@[simp] theorem model_public (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ θ R M D) (hm : Laws o d h μ T) {n : ℕ} (hn : n<T) :
    (model o d h hm).publicCost n=h.publicCost n := by funext i ω; exact if_pos hn

@[simp] theorem model_error (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ θ R M D) (hm : Laws o d h μ T) {n : ℕ} (hn : n<T) :
    (model o d h hm).error n=h.error n := by funext i ω; exact if_pos hn

@[simp] theorem model_drift (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ θ R M D) (hm : Laws o d h μ T) {n : ℕ} (hn : n<T) :
    (model o d h hm).drift n=h.drift n := by
  simp only [model, Primitive.stopped, primitive, stop, if_pos hn]

def actualM1Model {d K : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
    [MeasurableSingletonClass (Fin K)] {θ : Fin K → ℝ} {L W : ℝ}
    (h : PotentialInputs ℱ θ R M D) (hW : 0≤W) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : Laws (concreteMaps (R+M+D) L R W h.R_nonneg hW) (treeData d K W R) h μ T) :
    CNDProbability.M1Model ℱ μ θ R M D := model _ _ h hm

end Part2.CNDHorizon.Corrected
end

/-!
The corrected CND recursion's confidence center is covered on the original M1
confidence event. The score, estimator and pair radius are identified with
the computed state; no center-coverage field is added to the model.
-/

noncomputable section
set_option maxHeartbeats 1200000
open Set MeasureTheory Finset
open scoped BigOperators Matrix

namespace Part2.CNDHorizon.CorrectedConfidence

open CNDProcess

open CNDMainConfidence
variable {T : ℕ}

section Statistics
variable {ι E Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype E] [DecidableEq E] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [m₀ : MeasurableSpace Ω] {ℱ : Filtration ℕ m₀}
  {theta : ι → ℝ} {R M D : ℝ} {mu : Measure Ω} [IsProbabilityMeasure mu]

/-- The score sum in the probability library is the actual observed S state. -/
theorem actualScoreSum_eq_runS (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ theta R M D) (hm : CNDHorizon.Corrected.Laws o d h mu T)
    (hR : d.R ≠ 0) (n : ℕ) (hn : n≤T) (omega : Ω) :
    CNDNet.actualScoreSum (CNDHorizon.Corrected.model o d h hm) n omega =
      fun i => correctedRunS o d h.feedback n i omega := by
  funext i
  rw [correctedActual_statistic_identity o d h.feedback hR]
  unfold CNDNet.actualScoreSum
  apply Finset.sum_congr rfl
  intro t ht
  have htT : t<T := lt_of_lt_of_le (mem_range.mp ht) hn
  simp only [Corrected.model_action o d h hm htT, Corrected.model_p o d h hm htT,
    Corrected.model_drift o d h hm htT, Corrected.model_error o d h hm htT]
  change ((if h.action t omega = i then 1 else 0) - correctedRunProbability o d h.feedback t i omega) *
      (theta (h.action t omega) + h.drift t omega - h.error t (h.action t omega) omega) =
    ((if h.action t omega = i then 1 else 0) - correctedRunProbability o d h.feedback t i omega) * h.residual t omega
  rw [h.residual_eq]

/-- The implemented tangent inverse estimate is the actual-score estimator,
not an independently supplied confidence center. -/
theorem computed_estimate_eq_actualEstimator (o : DecisionMaps ι) (d : ExpertData ι E)
    (h : PotentialInputs ℱ theta R M D) (hm : CNDHorizon.Corrected.Laws o d h mu T)
    (hR : d.R ≠ 0) (n : ℕ) (hn : n≤T) (omega : Ω) :
    StatisticalMaps.estimate (correctedRun o d h.feedback n omega).1 =
      CNDNet.actualEstimator (CNDHorizon.Corrected.model o d h hm) n omega := by
  rw [CNDNet.actualEstimator, actualScoreSum_eq_runS o d h hm hR n hn omega]
  have hi := information_prefix
    (fun t a => (Corrected.model o d h hm).p t a omega)
    (fun t a => correctedRunProbability o d h.feedback t a omega) n
    (fun t ht => congrArg (fun p => fun a => p a omega) (Corrected.model_p o d h hm (lt_of_lt_of_le ht hn)))
  simp only [CNDPhysical.inverseInformation, hi]
  funext i
  exact correctedEstimate_is_actual_inverse_statistic o d h.feedback hR n omega i

theorem computed_rawPairRadius_eq_actual (o : DecisionMaps ι) (d : ExpertData ι E)
    (f : Feedback (ι := ι) ℱ) (hR : d.R ≠ 0) (n : ℕ) (omega : Ω) (H L R : ℝ) :
    StatisticalMaps.rawPairRadius H L R (correctedRun o d f n omega).1 =
      CNDPhysical.pairRadius (fun t a => correctedRunProbability o d f t a omega) n H L R := by
  funext i j
  unfold StatisticalMaps.rawPairRadius CNDPhysical.pairRadius
  change 2 * H * Real.sqrt (L * StatisticalMaps.resistance
      (fun i j => correctedRunV o d f n i j omega) i j) +
      (4 * H * L + R * Fintype.card ι) * StatisticalMaps.resistance
        (fun i j => correctedRunV o d f n i j omega) i j = _
  rw [correctedComputed_resistance_eq_actual o d f hR]

end Statistics

section ActualAlgorithm
variable {K : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {theta : Fin K → ℝ} {R M D W : ℝ}

def actualCenter (d : ℕ) (h : PotentialInputs ℱ theta R M D) (hW : 0 ≤ W)
    (L : ℝ) (n : ℕ) (omega : Ω) : Fin K → ℝ :=
  confidence (concreteMaps (R + M + D) L R W h.R_nonneg hW) (treeData d K W R)
    (correctedRun (concreteMaps (R + M + D) L R W h.R_nonneg hW) (treeData d K W R) h.feedback n omega)

def actualRadius (d : ℕ) (h : PotentialInputs ℱ theta R M D) (hW : 0 ≤ W)
    (L : ℝ) (n : ℕ) (omega : Ω) : Fin K → Fin K → ℝ :=
  radius (concreteMaps (R + M + D) L R W h.R_nonneg hW) (treeData d K W R)
    (correctedRun (concreteMaps (R + M + D) L R W h.R_nonneg hW) (treeData d K W R) h.feedback n omega)

/-- Measurability is unconditional, including infeasible confidence histories. -/
theorem actualCenter_measurable (d : ℕ) (h : PotentialInputs ℱ theta R M D) (hW : 0 ≤ W)
    (L : ℝ) (n : ℕ) : Measurable[ℱ n] (actualCenter d h hW L n) :=
  confidence_measurable (m := ℱ n) (correctedRun_measurable _ _ h.feedback n) _ _

theorem actualRadius_measurable (d : ℕ) (h : PotentialInputs ℱ theta R M D) (hW : 0 ≤ W)
    (L : ℝ) (n : ℕ) : Measurable[ℱ n] (actualRadius d h hW L n) :=
  radius_measurable (m := ℱ n) (correctedRun_measurable _ _ h.feedback n) _ _

theorem actualCenter_zero_R (d : ℕ) (h : PotentialInputs ℱ theta R M D) (hW : 0 ≤ W)
    (L : ℝ) (n : ℕ) (omega : Ω) (hR : R = 0) : actualCenter d h hW L n omega = 0 := by
  funext i
  simp [actualCenter, confidence, treeData, hR]

/-- The branched implementation is the actual saturated resistance radius,
also at R=0 where both are exactly zero. -/
theorem actualRadius_eq_actualSaturatedRadius (d : ℕ) (h : PotentialInputs ℱ theta R M D)
    (hW : 0 ≤ W) (L : ℝ) (n : ℕ) (omega : Ω) :
    actualRadius d h hW L n omega = CNDPhysical.actualSaturatedRadius
      (fun t a => correctedRunProbability (concreteMaps (R + M + D) L R W h.R_nonneg hW)
        (treeData d K W R) h.feedback t a omega) n (R + M + D) L R := by
  by_cases hz : R = 0
  · funext i j
    simp [actualRadius, radius, treeData, hz, CNDPhysical.actualSaturatedRadius,
      CNDPhysical.saturatedRadius]
  · change (if (treeData d K W R).R = 0 then _ else _) = _
    rw [if_neg (show (treeData d K W R).R ≠ 0 from hz)]
    exact correctedComputed_radius_eq_actual _ _ h.feedback hz n omega _ _ _

theorem actualRadius_eq_actualModelRadius (d : ℕ) (h : PotentialInputs ℱ theta R M D)
    (hW : 0 ≤ W) (L : ℝ) (mu : Measure Ω) [IsProbabilityMeasure mu]
    (hm : CNDHorizon.Corrected.Laws (concreteMaps (R + M + D) L R W h.R_nonneg hW)
      (treeData d K W R) h mu T) (n : ℕ) (hn : n≤T) (omega : Ω) :
    actualRadius d h hW L n omega = CNDPhysical.actualSaturatedRadius
      (fun t a => (CNDHorizon.Corrected.actualM1Model h hW mu hm).p t a omega) n (R + M + D) L R := by
  rw [actualRadius_eq_actualSaturatedRadius]
  apply radius_prefix
  intro t ht
  funext a
  exact (congrFun (congrFun (Corrected.model_p _ _ h hm (lt_of_lt_of_le ht hn)) a) omega).symm

/-- Original-space CI closure for the actual canonical algorithm. The only
stochastic inputs are PotentialInputs and the two CNDHorizon.Corrected.Laws laws. -/
theorem actual_center_confidence_event (d : ℕ) (h : PotentialInputs ℱ theta R M D)
    (hW : 0 ≤ W) (mu : Measure Ω) [IsProbabilityMeasure mu]
    (T : ℕ) (hT : 1 ≤ T) (hK : 2 ≤ K) {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (R + M + D) (CNDNet.paperLc (Fin K) T delta) R W h.R_nonneg hW)
      (treeData d K W R) h mu T) :
    ∃ G : Set Ω, mu.real Gᶜ ≤ delta ∧ ∀ omega ∈ G, ∀ n ≤ T, ∀ i j : Fin K,
      |(theta i - actualCenter d h hW (CNDNet.paperLc (Fin K) T delta) n omega i) -
        (theta j - actualCenter d h hW (CNDNet.paperLc (Fin K) T delta) n omega j)| ≤
          actualRadius d h hW (CNDNet.paperLc (Fin K) T delta) n omega i j := by
  by_cases hz : R = 0
  · refine ⟨Set.univ, by simpa using hdelta.le, ?_⟩
    intro omega _ n _ i j
    have hti : theta i = 0 := le_antisymm (by simpa [hz] using (h.theta_range i).2) (h.theta_range i).1
    have htj : theta j = 0 := le_antisymm (by simpa [hz] using (h.theta_range j).2) (h.theta_range j).1
    simp [actualCenter, actualRadius, confidence, radius, treeData, hz, hti, htj]
  · have hRpos : 0 < R := lt_of_le_of_ne h.R_nonneg (Ne.symm hz)
    have hH : 0 < R + M + D := by linarith [h.M_nonneg, h.D_nonneg]
    obtain ⟨G, hG, hcube⟩ := CNDNet.actual_confidence_cube_event
      (CNDHorizon.Corrected.actualM1Model h hW mu hm) T hT (by simpa using hK) hH hdelta hdelta1
    refine ⟨G, hG, ?_⟩
    intro omega homega n hn i j
    let L := CNDNet.paperLc (Fin K) T delta
    let o : DecisionMaps (Fin K) := concreteMaps (R + M + D) L R W h.R_nonneg hW
    let e := treeData d K W R
    have hcubestate : theta ∈ CNDNet.contrastCube
        (StatisticalMaps.estimate (correctedRun o e h.feedback n omega).1)
        (StatisticalMaps.rawPairRadius (R + M + D) L R (correctedRun o e h.feedback n omega).1) R := by
      rw [computed_estimate_eq_actualEstimator o e h hm hz n hn omega,
        computed_rawPairRadius_eq_actual o e h.feedback hz n omega]
      rw [pairRadius_prefix (fun t a => correctedRunProbability o e h.feedback t a omega)
        (fun t a => (Corrected.model o e h hm).p t a omega) n (R+M+D) L R
        (fun t ht => funext fun a => (congrFun (congrFun
          (Corrected.model_p o e h hm (lt_of_lt_of_le ht hn)) a) omega).symm)]
      exact hcube omega homega n hn
    have hbound := canonical_center_saturated_bound
      (StatisticalMaps.estimate (correctedRun o e h.feedback n omega).1) theta
      (StatisticalMaps.rawPairRadius (R + M + D) L R (correctedRun o e h.feedback n omega).1)
      R hRpos hcubestate i j
    change |(theta i - confidence o e (correctedRun o e h.feedback n omega) i) -
      (theta j - confidence o e (correctedRun o e h.feedback n omega) j)| ≤
        radius o e (correctedRun o e h.feedback n omega) i j
    have heR : e.R ≠ 0 := hz
    simp only [confidence, radius, if_neg heR]
    exact hbound

end ActualAlgorithm
end Part2.CNDHorizon.CorrectedConfidence

end

/-! The original public loss is computed from the actual canonical run.
Only primitive public-cost span is assumed; no loss, center, MGF, or tail
oracle is introduced. No absolute public baseline is bounded or integrated. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped BigOperators ProbabilityTheory
set_option maxHeartbeats 1000000

namespace Part2.CNDHorizon.CorrectedPublic
open CNDProcess
variable {d K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {θ : Fin K → ℝ} {R M D : ℝ}

export BoundedPublic (public_width_nonneg actual_broadcast_span)
def actualPublicLoss (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B)
    (t : ℕ) (i : Fin K) (ω : Ω) : ℝ :=
  let o := concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB)
  let a := treeData d K (B + 2 * D) R
  processLoss o a t (correctedRun o a h.feedback t ω) (h.broadcast t ω) i

theorem actualPublicLoss_encoded_measurable
    (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B) (t : ℕ) (i : Fin K) :
    Measurable[h.encoded t] (actualPublicLoss (d := d) h B L hB t i) := by
  let o := concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB)
  let a := treeData d K (B + 2 * D) R
  have hp : Measurable[h.encoded t] (fun ω => proxy o a t (correctedRun o a h.feedback t ω) i) :=
    (proxy_measurable (m := ℱ t) (correctedRun_measurable o a h.feedback t) o a t i).mono
      (show ℱ t ≤ h.encoded t from (h.past_le_pre t).trans le_sup_left) le_rfl
  have hb := (measurable_pi_apply i).comp (h.potential_broadcast_measurable t)
  exact hp.add hb

/-- The actual suggestion is a simplex point, including the W=0 branch.
Positive width uses the already proved actual Prod invariant, not a q field. -/
theorem actual_suggestion_simplex_closed
    (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hK : 2 ≤ K) (hT : T ≤ 2 ^ d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    {t : ℕ} (ht : t < T) (ω : Ω) :
    suggestion (treeData d K (B + 2 * D) R) t
      (correctedRun (concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB))
        (treeData d K (B + 2 * D) R) h.feedback t ω) ∈ CND.simplex := by
  have hW := public_width_nonneg h hB
  by_cases hz : B + 2 * D = 0
  · constructor
    · intro i
      simpa [suggestion, treeData, hz] using
        (inv_nonneg.mpr (Nat.cast_nonneg K) : 0 ≤ (K : ℝ)⁻¹)
    · have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
      simpa [suggestion, treeData, hz] using mul_inv_cancel₀ hKr
  · exact correctedActual_suggestion_simplex hK hT (R + M + D) L R (B + 2 * D)
      (by linarith [h.R_nonneg, h.M_nonneg, h.D_nonneg]) hL h.R_nonneg
      (lt_of_le_of_ne hW (Ne.symm hz)) h.feedback ω
      (fun t ht i j => actual_broadcast_span h B hc ht ω i j) ht

/-- The original actual loss has span 2W on the actual positive support.
The canonical minimizer, CND radius and actual q invariant are all derived. -/
theorem actual_public_geometry
    (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hK : 2 ≤ K) (hT : T ≤ 2 ^ d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    {t : ℕ} (ht : t < T) (ω : Ω) :
    let o := concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB)
    let a := treeData d K (B + 2 * D) R
    suggestion a t (correctedRun o a h.feedback t ω) ∈ CND.simplex ∧
    ∀ i j, 0 < correctedRunProbability o a h.feedback t i ω →
      0 < correctedRunProbability o a h.feedback t j ω →
      |actualPublicLoss (d := d) h B L hB t i ω - actualPublicLoss (d := d) h B L hB t j ω| ≤
        2 * (B + 2 * D) := by
  let o := concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB)
  let a := treeData d K (B + 2 * D) R
  let s := correctedRun o a h.feedback t ω
  have hr := correctedConcrete_radius_isCND (R + M + D) L R (B + 2 * D)
    (by linarith [h.R_nonneg, h.M_nonneg, h.D_nonneg]) hL h.R_nonneg
    (public_width_nonneg h hB) a rfl h.feedback t ω
  have hp := correctedRunProbability_simplex o a h.feedback t ω
  have hmin := extendedProx_minimizes (B + 2 * D) (public_width_nonneg h hB)
    (confidence o a s, (radius o a s, suggestion a t s)) hr
  refine ⟨actual_suggestion_simplex_closed h B L hB hL hK hT hc ht ω, ?_⟩
  intro i j hi hj
  exact CNDMatrixProx.minimizer_public_support_span (confidence o a s) (radius o a s)
    (suggestion a t s) (probability o a t s) (h.broadcast t ω) (B + 2 * D)
    hr (public_width_nonneg h hB) hp hmin
    (fun i j => actual_broadcast_span h B hc ht ω i j) i j hi hj

/-- Extension by zero after the specified horizon avoids imposing any public
span or Prod invariant beyond the original theorem's time horizon. -/
def horizonPublicLoss (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B)
    (T t : ℕ) (i : Fin K) (ω : Ω) : ℝ :=
  if t < T then actualPublicLoss (d := d) h B L hB t i ω else 0

theorem horizonPublicLoss_measurable
    (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B) (T t : ℕ) (i : Fin K) :
    Measurable[h.encoded t] (horizonPublicLoss (d := d) h B L hB T t i) := by
  unfold horizonPublicLoss
  split_ifs
  · exact actualPublicLoss_encoded_measurable h B L hB t i
  · exact measurable_const

theorem horizonPublicLoss_span
    (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hK : 2 ≤ K) (hT : T ≤ 2 ^ d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (t : ℕ) (ω : Ω) (i j : Fin K)
    (hi : 0 < correctedRunProbability
      (concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB))
      (treeData d K (B + 2 * D) R) h.feedback t i ω)
    (hj : 0 < correctedRunProbability
      (concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB))
      (treeData d K (B + 2 * D) R) h.feedback t j ω) :
    |horizonPublicLoss (d := d) h B L hB T t i ω - horizonPublicLoss (d := d) h B L hB T t j ω| ≤
      2 * (B + 2 * D) := by
  unfold horizonPublicLoss
  split_ifs with ht
  · exact (actual_public_geometry h B L hB hL hK hT hc ht ω).2 i j hi hj
  · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (public_width_nonneg h hB)

section Probability
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- All actual public residual sums up to the original horizon agree with
the zero extension, pointwise and before taking any probability or event. -/
theorem horizon_public_interval_eq
    (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB))
      (treeData d K (B + 2 * D) R) h μ T)
    {u n : ℕ} (hu : u + n ≤ T) (ω : Ω) :
    let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
    CNDPayment.intervalSum (CNDPayment.actualPublicResidual m
      (horizonPublicLoss (d := d) h B L hB T)) u n ω =
    CNDPayment.intervalSum (CNDPayment.actualPublicResidual m
      (actualPublicLoss (d := d) h B L hB)) u n ω := by
  dsimp only
  apply sum_congr rfl
  intro t ht
  have htn : u + t < T := by have := mem_range.mp ht; omega
  simp only [CNDPayment.actualPublicResidual, horizonPublicLoss, if_pos htn]

/-- Complete corrected run payment/M2/M3 probability ledger. The public-loss
measurability and support span have been discharged from primitive inputs. -/
theorem actual_public_payment_encoding_joint_delta
    (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hK : 2 ≤ K) (hT : T ≤ 2 ^ d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB))
      (treeData d K (B + 2 * D) R) h μ T)
    {δg δl δa δe : ℝ} (hδg : 0 < δg) (hδl : 0 < δl)
    (hδa0 : 0 < δa) (hδa1 : δa < 1) (hδe0 : 0 < δe) (hδe1 : δe < 1) :
    let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
    μ.real {ω |
      (∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
        CNDPayment.paymentEnvelope m (CNDInformation.canonicalChart (Fin K)) (R + M + D) L T u n δg δl ω <
          CNDPayment.intervalSum (CNDPayment.observablePayment m (CNDPayment.actualRadius m (R + M + D) L)) u n ω) ∨
      (∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
        (B + 2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((T : ℝ) ^ 2 / δa)) <
          CNDPayment.intervalSum (CNDPayment.actualPublicResidual m (actualPublicLoss (d := d) h B L hB)) u n ω) ∨
      (∃ k : Fin K, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
        (2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((K : ℝ) * (T : ℝ) ^ 2 / δe)) <
          CNDPayment.intervalSum (CNDPayment.encodingDifference m k) u n ω)} ≤ δg + δl + δa + δe := by
  let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
  have ht := CNDPayment.payment_public_encoding_joint_delta m
    (horizonPublicLoss (d := d) h B L hB T) (public_width_nonneg h hB)
    (by
      intro t i
      by_cases ht : t<T
      · simpa only [m,CNDHorizon.Corrected.actualM1Model, CNDHorizon.Corrected.model,
          Primitive.stopped, CNDHorizon.Corrected.primitive, if_pos ht] using
          horizonPublicLoss_measurable h B L hB T t i
      · have he : horizonPublicLoss (d:=d) h B L hB T t i=fun _ => 0 := by
          funext ω; simp only [horizonPublicLoss,if_neg ht]
        rw [he]; exact measurable_const)
    (by
      intro t ω i j hi hj
      by_cases ht : t<T
      · simp only [m,CNDHorizon.Corrected.actualM1Model, CNDHorizon.Corrected.model,
          Primitive.stopped, CNDHorizon.Corrected.primitive, stopP, if_pos ht] at hi hj
        exact horizonPublicLoss_span h B L hB hL hK hT hc t ω i j hi hj
      · simp only [horizonPublicLoss, if_neg ht, sub_self, abs_zero]
        exact mul_nonneg (by norm_num) (public_width_nonneg h hB))
    (R + M + D) L (by linarith [h.R_nonneg, h.M_nonneg, h.D_nonneg]) hL T
    hδg hδl hδa0 hδa1 hδe0 hδe1
  apply (measureReal_mono (show _ ⊆ _ from ?_)).trans ht
  intro ω hw
  rcases hw with hp | ha | he
  · exact Or.inl hp
  · right; left
    rcases ha with ⟨u,n,hu,hn,hbad⟩
    refine ⟨u,n,hu,hn,?_⟩
    rwa [horizon_public_interval_eq h B L hB hm hu ω]
  · right; right
    simpa only [Fintype.card_fin] using he

end Probability
end Part2.CNDHorizon.CorrectedPublic
end

/-! Pointwise and interval conversion on the actual corrected CND run.
Coverage is an explicit eventwise input only to these deterministic helpers;
the final original-space probability assembly supplies it from ConfidenceBridge. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped BigOperators ProbabilityTheory
set_option maxHeartbeats 1200000

namespace Part2.CNDHorizon.CorrectedPhysical
open CNDProcess CNDHorizon.CorrectedPublic
variable {d K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {θ : Fin K → ℝ} {R M D : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

variable (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B)
  (hm : CNDHorizon.Corrected.Laws
    (concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB))
    (treeData d K (B + 2 * D) R) h μ T)

/-- The finite physical-conversion surrogate is exactly the actual public
loss computed by the concrete recursive run, including its moving gauge. -/
theorem actual_surrogate_eq_loss (t : ℕ) (ht : t<T) (ω : Ω) (i : Fin K) :
    let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
    CNDPhysicalRegret.surrogate
      (CNDHorizon.CorrectedConfidence.actualCenter d h (public_width_nonneg h hB) L t ω)
      (fun j => m.p t j ω) (fun j => h.publicCost t j ω) (fun j => h.error t j ω)
      (CNDHorizon.CorrectedConfidence.actualRadius d h (public_width_nonneg h hB) L t ω) i =
      actualPublicLoss (d := d) h B L hB t i ω := by
  dsimp only
  simp only [CNDHorizon.Corrected.actualM1Model, CNDHorizon.Corrected.model,
    Primitive.stopped, CNDHorizon.Corrected.primitive, stopP, if_pos ht]

  let o := concreteMaps (K := K) (R + M + D) L R (B + 2 * D) h.R_nonneg (public_width_nonneg h hB)
  let a := treeData d K (B + 2 * D) R
  let s := correctedRun o a h.feedback t ω
  change (confidence o a s i - (∑ j, probability o a t s j * confidence o a s j) -
      (∑ j, probability o a t s j * radius o a s i j)) +
      (h.publicCost t i ω + h.error t i ω) =
    (confidence o a s i - (∑ j, radius o a s i j * probability o a t s j) -
      (∑ j, probability o a t s j * confidence o a s j)) +
      (h.publicCost t i ω + h.error t i ω)
  have he : (∑ j, radius o a s i j * probability o a t s j) =
      ∑ j, probability o a t s j * radius o a s i j :=
    sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he]
  ring

/-- The selected finite-conversion payment uses the same original saturated
radius and computed p as the unconditional payment concentration theorem. -/
theorem actual_payment_eq_observable (t : ℕ) (ht : t<T) (ω : Ω) :
    let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
    CNDPhysicalRegret.payment
      (CNDHorizon.CorrectedConfidence.actualRadius d h (public_width_nonneg h hB) L t ω)
      (fun j => m.p t j ω) (h.action t ω) =
    CNDPayment.observablePayment m (CNDPayment.actualRadius m (R + M + D) L) t ω := by
  dsimp only
  rw [CNDHorizon.CorrectedConfidence.actualRadius_eq_actualModelRadius d h (public_width_nonneg h hB) L μ hm t (Nat.le_of_lt ht) ω]
  simp only [CNDPayment.observablePayment, CNDHorizon.Corrected.actualM1Model,
    CNDHorizon.Corrected.model, Primitive.stopped, CNDHorizon.Corrected.primitive, stop, if_pos ht]
  rfl

/-- Original one-step physical regret is bounded by the actual proxy regret,
actual public sampling residual, observable payment, and encoding difference.
No target decomposition or private-deficit bound is assumed. -/
theorem actual_physical_step_le (t : ℕ) (ht : t<T) (ω : Ω) (k : Fin K)
    (hcover : ∀ i j,
      |(θ i - CNDHorizon.CorrectedConfidence.actualCenter d h (public_width_nonneg h hB) L t ω i) -
        (θ j - CNDHorizon.CorrectedConfidence.actualCenter d h (public_width_nonneg h hB) L t ω j)| ≤
      CNDHorizon.CorrectedConfidence.actualRadius d h (public_width_nonneg h hB) L t ω i j) :
    let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
    h.physical t (h.action t ω) ω - h.physical t k ω ≤
      ((∑ j, m.p t j ω * actualPublicLoss (d := d) h B L hB t j ω) -
        actualPublicLoss (d := d) h B L hB t k ω) +
      CNDPayment.actualPublicResidual m (actualPublicLoss (d := d) h B L hB) t ω +
      CNDPayment.observablePayment m (CNDPayment.actualRadius m (R + M + D) L) t ω +
      CNDPayment.encodingDifference m k t ω := by
  let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
  let c := CNDHorizon.CorrectedConfidence.actualCenter d h (public_width_nonneg h hB) L t ω
  let r := CNDHorizon.CorrectedConfidence.actualRadius d h (public_width_nonneg h hB) L t ω
  let p := fun j => m.p t j ω
  have hc : ∀ i j, |(θ i - θ j) - (c i - c j)| ≤ r i j := by
    intro i j
    convert hcover i j using 1 <;> congr 1 <;> ring
  have hi := (CNDPhysicalRegret.confidence_controls_actual_deficit θ c p r
    (fun j => m.p_nonneg t ω j) (m.p_sum t ω) hc (h.action t ω)).2
  have hk := (CNDPhysicalRegret.confidence_controls_actual_deficit θ c p r
    (fun j => m.p_nonneg t ω j) (m.p_sum t ω) hc k).1
  have hid := CNDPhysicalRegret.physical_identity θ c p
    (fun j => h.publicCost t j ω) (fun j => h.error t j ω) (fun _ => 0) r
    (h.drift t ω) (h.action t ω) k
  have heq (i : Fin K) : CNDPhysicalRegret.surrogate c p
      (fun j => h.publicCost t j ω) (fun j => h.error t j ω) r i =
      actualPublicLoss (d := d) h B L hB t i ω := actual_surrogate_eq_loss h B L hB hm t ht ω i
  simp_rw [heq] at hid
  have hpayment := actual_payment_eq_observable h B L hB hm t ht ω
  change CNDPhysicalRegret.payment r p (h.action t ω) = _ at hpayment
  rw [hpayment] at hi
  change h.publicCost t (h.action t ω) ω + θ (h.action t ω) + h.drift t ω -
    (h.publicCost t k ω + θ k + h.drift t ω) ≤ _
  simp only [CNDPhysicalRegret.physical, CNDPhysicalRegret.avg, add_zero] at hid
  simp only [CNDPayment.actualPublicResidual, CNDPayment.encodingDifference,
    CNDHorizon.Corrected.actualM1Model, CNDHorizon.Corrected.model, Primitive.stopped,
    CNDHorizon.Corrected.primitive, stop, if_pos ht]
  change _ ≤ ((∑ j, p j * actualPublicLoss (d := d) h B L hB t j ω) -
    actualPublicLoss (d := d) h B L hB t k ω) +
    (actualPublicLoss (d := d) h B L hB t (h.action t ω) ω -
      ∑ j, p j * actualPublicLoss (d := d) h B L hB t j ω) +
    CNDPayment.observablePayment m (CNDPayment.actualRadius m (R + M + D) L) t ω +
    (h.error t k ω - h.error t (h.action t ω) ω)
  linarith

theorem actual_proxy_interval_le (hL : 0 ≤ L) (hK : 2 ≤ K) (hT : T ≤ 2 ^ d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (u n : ℕ) (hu : u + n ≤ T) (k : Fin K) (ω : Ω) :
    let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
    (∑ t ∈ Ico u (u + n),
      ((∑ j, m.p t j ω * actualPublicLoss (d := d) h B L hB t j ω) -
        actualPublicLoss (d := d) h B L hB t k ω)) ≤
      32 * (B + 2 * D) * Real.sqrt ((n : ℝ) * CNDProd.logExperts d K) := by
  have hp (t : ℕ) (ht : t∈Ico u (u+n)) : t<T :=
    lt_of_lt_of_le (mem_Ico.mp ht).2 hu
  dsimp only
  have he : (∑ t ∈ Ico u (u+n),
      ((∑ j, (CNDHorizon.Corrected.actualM1Model (d:=d) h (public_width_nonneg h hB) μ hm).p t j ω *
        actualPublicLoss (d:=d) h B L hB t j ω) - actualPublicLoss (d:=d) h B L hB t k ω)) =
      ∑ t ∈ Ico u (u+n), ((∑ j, correctedRunProbability
        (concreteMaps (R+M+D) L R (B+2*D) h.R_nonneg (public_width_nonneg h hB))
        (treeData d K (B+2*D) R) h.feedback t j ω * actualPublicLoss (d:=d) h B L hB t j ω) -
        actualPublicLoss (d:=d) h B L hB t k ω) := by
    apply sum_congr rfl
    intro t ht
    simp only [CNDHorizon.Corrected.actualM1Model, CNDHorizon.Corrected.model,
      Primitive.stopped, CNDHorizon.Corrected.primitive, stopP, if_pos (hp t ht)]
  rw [he]
  have hb : ∀ t < T, ∀ i j, h.broadcast t ω j - h.broadcast t ω i ≤ B + 2 * D :=
    fun t ht i j => actual_broadcast_span h B hc ht ω i j
  have hH : 0 ≤ R + M + D := by linarith [h.R_nonneg, h.M_nonneg, h.D_nonneg]
  by_cases hz : B + 2 * D = 0
  · have hzbound := correctedActual_zero_width_proxy_interval (d := d) (T := T)
      (R + M + D) L R hH hL h.R_nonneg h.feedback ω
      (by simpa only [hz] using hb) u (u+n) hu k
    simpa only [actualPublicLoss, hz, mul_zero, zero_mul, CNDHorizon.Corrected.actualM1Model,
      CNDHorizon.Corrected.model, PotentialInputs.feedback] using hzbound
  · have ht := correctedActual_proxy_interval hK hT (R + M + D) L R (B + 2 * D)
      hH hL h.R_nonneg (lt_of_le_of_ne (public_width_nonneg h hB) (Ne.symm hz))
      h.feedback ω hb u (u+n) (Nat.le_add_right u n) hu k
    simpa only [actualPublicLoss, Nat.add_sub_cancel_left, CNDHorizon.Corrected.actualM1Model, CNDHorizon.Corrected.model] using ht

theorem sum_Ico_eq_intervalSum (X : ℕ → Ω → ℝ) (u n : ℕ) (ω : Ω) :
    (∑ t ∈ Ico u (u+n), X t ω) = CNDPayment.intervalSum X u n ω := by
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, CNDPayment.intervalSum]

/-- Actual bounded corrected run Ico regret, with the original deterministic
32W proxy term and the three actual bounded probability-ledger sums. -/
theorem actual_physical_interval_le (hL : 0 ≤ L) (hK : 2 ≤ K) (hT : T ≤ 2 ^ d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (u n : ℕ) (hu : u + n ≤ T) (k : Fin K) (ω : Ω)
    (hcover : ∀ t < T, ∀ i j,
      |(θ i - CNDHorizon.CorrectedConfidence.actualCenter d h (public_width_nonneg h hB) L t ω i) -
        (θ j - CNDHorizon.CorrectedConfidence.actualCenter d h (public_width_nonneg h hB) L t ω j)| ≤
      CNDHorizon.CorrectedConfidence.actualRadius d h (public_width_nonneg h hB) L t ω i j) :
    let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
    (∑ t ∈ Ico u (u+n), (h.physical t (h.action t ω) ω - h.physical t k ω)) ≤
      32 * (B + 2 * D) * Real.sqrt ((n : ℝ) * CNDProd.logExperts d K) +
      CNDPayment.intervalSum (CNDPayment.actualPublicResidual m (actualPublicLoss (d := d) h B L hB)) u n ω +
      CNDPayment.intervalSum (CNDPayment.observablePayment m (CNDPayment.actualRadius m (R + M + D) L)) u n ω +
      CNDPayment.intervalSum (CNDPayment.encodingDifference m k) u n ω := by
  let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
  have hs := sum_le_sum (s := Ico u (u+n)) (fun t ht =>
    actual_physical_step_le h B L hB hm t (lt_of_lt_of_le (mem_Ico.mp ht).2 hu) ω k
      (hcover t (lt_of_lt_of_le (mem_Ico.mp ht).2 hu)))
  simp only [sum_add_distrib] at hs
  have hp := actual_proxy_interval_le h B L hB hm hL hK hT hc u n hu k ω
  rw [sum_Ico_eq_intervalSum, sum_Ico_eq_intervalSum, sum_Ico_eq_intervalSum] at hs
  linarith

end Part2.CNDHorizon.CorrectedPhysical
end

noncomputable section
open MeasureTheory Finset
open scoped BigOperators

namespace Part2.CNDHorizon.CorrectedEvents

variable {K d T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {θ : Fin K → ℝ} {R M D : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
open CNDProcess CNDHorizon.CorrectedPublic

/-- All four simultaneous conclusions refer to one computed corrected run. -/
def MainEvent (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δg δl δa δe : ℝ)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (R + M + D) (CNDNet.paperLc (Fin K) T δc) R (B + 2 * D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B + 2 * D) R) h μ T)
    (ω : Ω) : Prop :=
  let L := CNDNet.paperLc (Fin K) T δc
  let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
  (∀ n ≤ T, ∀ i j : Fin K,
    |(θ i - CNDHorizon.CorrectedConfidence.actualCenter d h (public_width_nonneg h hB) L n ω i) -
      (θ j - CNDHorizon.CorrectedConfidence.actualCenter d h (public_width_nonneg h hB) L n ω j)| ≤
        CNDHorizon.CorrectedConfidence.actualRadius d h (public_width_nonneg h hB) L n ω i j) ∧
  (∀ u n : ℕ, u + n ≤ T → 0 < n →
    CNDPayment.intervalSum
      (CNDPayment.observablePayment m (CNDPayment.actualRadius m (R + M + D) L)) u n ω ≤
    CNDPayment.paymentEnvelope m (CNDInformation.canonicalChart (Fin K))
      (R + M + D) L T u n δg δl ω) ∧
  (∀ u n : ℕ, u + n ≤ T → 0 < n →
    CNDPayment.intervalSum
      (CNDPayment.actualPublicResidual m (actualPublicLoss (d := d) h B L hB)) u n ω ≤
      (B + 2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((T : ℝ)^2 / δa))) ∧
  (∀ k : Fin K, ∀ u n : ℕ, u + n ≤ T → 0 < n →
    CNDPayment.intervalSum (CNDPayment.encodingDifference m k) u n ω ≤
      (2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((K : ℝ) * (T : ℝ)^2 / δe)))

/-- Measurable common good event, without a confidence, payment or tail field
in the model. A measurable hull also covers the nonmeasurable CI witness. -/
theorem corrected_run_main_event
    (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    {δc δg δl δa δe : ℝ} (hδc : 0 < δc) (hδc1 : δc ≤ 1)
    (hδg : 0 < δg) (hδl : 0 < δl)
    (hδa : 0 < δa) (hδa1 : δa < 1) (hδe : 0 < δe) (hδe1 : δe < 1)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (R + M + D) (CNDNet.paperLc (Fin K) T δc) R (B + 2 * D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B + 2 * D) R) h μ T) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc + δg + δl + δa + δe ∧
      ∀ ω ∈ G, MainEvent (d := d) (T := T) h B hB δc δg δl δa δe hm ω := by
  classical
  let L := CNDNet.paperLc (Fin K) T δc
  let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
  let Bad : Set Ω := {ω |
    (∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      CNDPayment.paymentEnvelope m (CNDInformation.canonicalChart (Fin K))
        (R + M + D) L T u n δg δl ω <
      CNDPayment.intervalSum
        (CNDPayment.observablePayment m (CNDPayment.actualRadius m (R + M + D) L)) u n ω) ∨
    (∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      (B + 2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((T : ℝ)^2 / δa)) <
      CNDPayment.intervalSum
        (CNDPayment.actualPublicResidual m (actualPublicLoss (d := d) h B L hB)) u n ω) ∨
    (∃ k : Fin K, ∃ u n : ℕ, u + n ≤ T ∧ 0 < n ∧
      (2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((K : ℝ) * (T : ℝ)^2 / δe)) <
      CNDPayment.intervalSum (CNDPayment.encodingDifference m k) u n ω)}
  obtain ⟨C, hC, hcover⟩ := CNDHorizon.CorrectedConfidence.actual_center_confidence_event d h
    (public_width_nonneg h hB) μ T hT0 hK hδc hδc1 hm
  have hL : 0 ≤ L := le_trans (by norm_num) (CNDNet.paper_Lc_budget (ι := Fin K) T hδc hδc1).1
  have hBad : μ.real Bad ≤ δg + δl + δa + δe :=
    actual_public_payment_encoding_joint_delta h B L hB hL hK hT hc hm
      hδg hδl hδa hδa1 hδe hδe1
  let E := toMeasurable μ (Cᶜ ∪ Bad)
  refine ⟨Eᶜ, (measurableSet_toMeasurable μ _).compl, ?_, ?_⟩
  · have hbound := (measureReal_union_le Cᶜ Bad).trans (add_le_add hC hBad)
    simpa only [E, compl_compl, measureReal_def, measure_toMeasurable, add_assoc]
      using hbound
  · intro ω hω
    have hnot : ω ∉ Cᶜ ∪ Bad := fun hw => hω (subset_toMeasurable μ _ hw)
    have hωC : ω ∈ C := by
      by_contra hw
      exact hnot (Or.inl hw)
    have hωB : ω ∉ Bad := fun hw => hnot (Or.inr hw)
    refine ⟨hcover ω hωC, ?_, ?_, ?_⟩
    · intro u n hu hn
      exact le_of_not_gt fun hb => hωB (Or.inl ⟨u,n,hu,hn,hb⟩)
    · intro u n hu hn
      exact le_of_not_gt fun hb => hωB (Or.inr (Or.inl ⟨u,n,hu,hn,hb⟩))
    · intro k u n hu hn
      exact le_of_not_gt fun hb => hωB (Or.inr (Or.inr ⟨k,u,n,hu,hn,hb⟩))

end Part2.CNDHorizon.CorrectedEvents
end
