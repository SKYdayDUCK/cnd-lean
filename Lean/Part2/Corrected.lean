import Part2.CorrectedModel
import Part2.PseudoNoise
import Part2.PseudoTracking

/-! Appendix M.2. The interval and path statements (27)–(29), pseudo
regret (34), and their simultaneous version for the corrected recursion.
Only the two original sampling laws are imposed on this recursion. The
common event pays for the private confidence event once, and separates
the two encoding tails. The horizon depth can always be set to Nat.clog 2 T. -/

noncomputable section
open MeasureTheory Finset
open scoped BigOperators
set_option maxHeartbeats 1600000

namespace Part2.CNDHorizon.CorrectedMain
open CNDProcess CNDHorizon.CorrectedPublic CNDHorizon.CorrectedEvents

variable {d K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {θ : Fin K → ℝ} {R M D : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]


export BoundedMain (intervalRegret pathRegret switchCount publicCoefficient
  publicCoefficient_nonneg public_terms_eq_coefficient)

section ActualLedger
variable (h : PotentialInputs ℱ θ R M D) (B L : ℝ) (hB : 0 ≤ B)
  (hm : CNDHorizon.Corrected.Laws
    (concreteMaps (K := K) (R + M + D) L R (B + 2 * D)
      h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B + 2 * D) R) h μ T)

def actualLedger (t : ℕ) (ω : Ω) : ℝ :=
  let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
  CNDPayment.observablePayment m (CNDPayment.actualRadius m (R + M + D) L) t ω

def actualBudgetQ (u n : ℕ) (ω : Ω) : ℝ :=
  let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
  CNDPayment.actualQ m (CNDInformation.canonicalChart (Fin K)) (R + M + D) L u n ω

def globalBudget (T : ℕ) (δg : ℝ) (ω : Ω) : ℝ :=
  min ((4 * R / CNDPhysical.c0) * (T : ℝ))
    (4 * actualBudgetQ h B L hB hm 0 T ω + (4 * R / CNDPhysical.c0) * Real.log (1 / δg))

def exactPaymentEnvelope (T u n : ℕ) (δg δl : ℝ) (ω : Ω) : ℝ :=
  min ((4 * R / CNDPhysical.c0) * (n : ℝ))
    (min (4 * actualBudgetQ h B L hB hm u n ω +
      (4 * R / CNDPhysical.c0) * Real.log ((T : ℝ)^2 / δl))
      (globalBudget h B L hB hm T δg ω))

theorem ledger_nonneg (hL : 0 ≤ L) (t : ℕ) (ω : Ω) :
    0 ≤ actualLedger h B L hB hm t ω := by
  let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
  exact (CNDPayment.observablePayment_bounds m (CNDPayment.actualRadius m (R + M + D) L)
    (4 * R / CNDPhysical.c0)
    (CNDPayment.actualRadius_bounds m (R + M + D) L
      (by linarith [h.R_nonneg, h.M_nonneg, h.D_nonneg]) hL) t ω).1

/-- The repeated global cap is retained exactly as in equation (28). -/
theorem paymentEnvelope_eq_exact {u n T : ℕ} (hu : u + n ≤ T)
    (δg δl : ℝ) (ω : Ω) :
    let m := CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm
    CNDPayment.paymentEnvelope m (CNDInformation.canonicalChart (Fin K))
      (R + M + D) L T u n δg δl ω =
      exactPaymentEnvelope h B L hB hm T u n δg δl ω := by
  have hC : 0 ≤ 4 * R / CNDPhysical.c0 :=
    div_nonneg (mul_nonneg (by norm_num) h.R_nonneg) CNDPhysical.c0_pos.le
  have hcap : (4 * R / CNDPhysical.c0) * (n : ℝ) ≤
      (4 * R / CNDPhysical.c0) * (T : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact_mod_cast (show n ≤ T by omega)
  dsimp only [CNDPayment.paymentEnvelope, exactPaymentEnvelope, globalBudget, actualBudgetQ]
  symm
  calc
    _ = min (min ((4 * R / CNDPhysical.c0) * (n : ℝ))
        ((4 * R / CNDPhysical.c0) * (T : ℝ)))
      (min (4 * CNDPayment.actualQ
        (CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm)
        (CNDInformation.canonicalChart (Fin K)) (R + M + D) L 0 T ω +
        (4 * R / CNDPhysical.c0) * Real.log (1 / δg))
        (4 * CNDPayment.actualQ
        (CNDHorizon.Corrected.actualM1Model (d := d) h (public_width_nonneg h hB) μ hm)
        (CNDInformation.canonicalChart (Fin K)) (R + M + D) L u n ω +
        (4 * R / CNDPhysical.c0) * Real.log ((T : ℝ)^2 / δl))) := by ac_rfl
    _ = _ := by rw [min_eq_left hcap]

/-- Every deterministic partition counts the very same actual ledger once. -/
theorem ledger_partition_exact (T : ℕ) (P : Intervals.Partition (range T)) (ω : Ω) :
    (∑ j ∈ P.labels, ∑ t ∈ P.block j, actualLedger h B L hB hm t ω) =
      CNDPayment.intervalSum (actualLedger h B L hB hm) 0 T ω := by
  simpa only [CNDPayment.intervalSum, Nat.zero_add] using
    P.sum_blocks (fun t => actualLedger h B L hB hm t ω)

theorem zero_R_ledger (hR : R = 0) (t : ℕ) (ω : Ω) :
    actualLedger h B L hB hm t ω = 0 := by
  simp [actualLedger, CNDPayment.observablePayment, CNDPayment.paymentAt,
    CNDPayment.rowMean, CNDPayment.actualRadius, hR,
    CNDPhysical.actualSaturatedRadius, CNDPhysical.saturatedRadius]

theorem zero_R_Q (hR : R = 0) (u n : ℕ) (ω : Ω) :
    actualBudgetQ h B L hB hm u n ω = 0 := by
  simp [actualBudgetQ, CNDPayment.actualQ, CNDInformation.branchedQ, hR]

theorem zero_R_globalBudget (hR : R = 0) (T : ℕ) (δg : ℝ) (ω : Ω) :
    globalBudget h B L hB hm T δg ω = 0 := by
  simp [globalBudget, zero_R_Q h B L hB hm hR, hR]

end ActualLedger

section EventConsequences
variable (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
  (δc δg δl δa δe : ℝ)
  (hm : CNDHorizon.Corrected.Laws
    (concreteMaps (K := K) (R + M + D) (CNDNet.paperLc (Fin K) T δc) R (B + 2 * D)
      h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B + 2 * D) R) h μ T)

theorem event_interval_physical (hL : 0 ≤ CNDNet.paperLc (Fin K) T δc)
    (hK : 2 ≤ K) (hT : T ≤ 2^d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (ω : Ω) (hω : MainEvent (d := d) (T := T) h B hB δc δg δl δa δe hm ω)
    (u n : ℕ) (hu : u + n ≤ T) (hn : 0 < n) (k : Fin K) :
    intervalRegret h u n k ω ≤
      32 * (B + 2 * D) * Real.sqrt ((n : ℝ) * CNDProd.logExperts d K) +
      (B + 2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((T : ℝ)^2 / δa)) +
      (2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((K : ℝ) * (T : ℝ)^2 / δe)) +
      CNDPayment.intervalSum
        (actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm) u n ω := by
  have hp := CNDHorizon.CorrectedPhysical.actual_physical_interval_le h B
    (CNDNet.paperLc (Fin K) T δc) hB hm hL hK hT hc u n hu k ω
    (fun t ht i j => hω.1 t (Nat.le_of_lt ht) i j)
  have ha := hω.2.2.1 u n hu hn
  have he := hω.2.2.2 k u n hu hn
  change intervalRegret h u n k ω ≤ _ at hp
  change _ ≤ _ + _ + _ + CNDPayment.intervalSum
    (actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm) u n ω
  unfold actualLedger
  linarith

theorem event_interval_coefficient (hL : 0 ≤ CNDNet.paperLc (Fin K) T δc)
    (hK : 2 ≤ K) (hT : T ≤ 2^d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (ω : Ω) (hω : MainEvent (d := d) (T := T) h B hB δc δg δl δa δe hm ω)
    (u n : ℕ) (hu : u + n ≤ T) (hn : 0 < n) (k : Fin K) :
    intervalRegret h u n k ω ≤ publicCoefficient d K T B D δa δe * Real.sqrt (n : ℝ) +
      ∑ t ∈ Ico u (u+n), actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm t ω := by
  have hi := event_interval_physical h B hB δc δg δl δa δe hm hL hK hT hc ω hω u n hu hn k
  rw [public_terms_eq_coefficient] at hi
  rw [CNDHorizon.CorrectedPhysical.sum_Ico_eq_intervalSum]
  exact hi

theorem event_payment_exact
    (ω : Ω) (hω : MainEvent (d := d) (T := T) h B hB δc δg δl δa δe hm ω)
    (u n : ℕ) (hu : u + n ≤ T) (hn : 0 < n) :
    CNDPayment.intervalSum (actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm) u n ω ≤
      exactPaymentEnvelope h B (CNDNet.paperLc (Fin K) T δc) hB hm T u n δg δl ω := by
  have hp := hω.2.1 u n hu hn
  rw [paymentEnvelope_eq_exact h B (CNDNet.paperLc (Fin K) T δc) hB hm hu δg δl ω] at hp
  exact hp

theorem event_global_budget (hT0 : 1 ≤ T)
    (ω : Ω) (hω : MainEvent (d := d) (T := T) h B hB δc δg δl δa δe hm ω) :
    CNDPayment.intervalSum (actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm) 0 T ω ≤
      globalBudget h B (CNDNet.paperLc (Fin K) T δc) hB hm T δg ω := by
  have hp := event_payment_exact h B hB δc δg δl δa δe hm ω hω 0 T (by omega) (by omega)
  exact hp.trans ((min_le_right _ _).trans (min_le_right _ _))

theorem event_posthoc_path (hL : 0 ≤ CNDNet.paperLc (Fin K) T δc)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (ω : Ω) (hω : MainEvent (d := d) (T := T) h B hB δc δg δl δa δe hm ω)
    (path : ℕ → Fin K) :
    pathRegret h T path ω ≤
      publicCoefficient d K T B D δa δe *
        Real.sqrt ((T : ℝ) * ((switchCount T path + 1 : ℕ) : ℝ)) +
      globalBudget h B (CNDNet.paperLc (Fin K) T δc) hB hm T δg ω := by
  cases T with
  | zero => omega
  | succ N =>
    have hlocal : ∀ a b : ℕ, Icc a b ⊆ range (N+1) → ∀ k : Fin K,
        (∑ t ∈ Icc a b, (h.physical t (h.action t ω) ω - h.physical t k ω)) ≤
        publicCoefficient d K (N+1) B D δa δe * Real.sqrt ((Icc a b).card : ℝ) +
          ∑ t ∈ Icc a b, actualLedger h B (CNDNet.paperLc (Fin K) (N+1) δc) hB hm t ω := by
      intro a b hsub k
      by_cases hab : a ≤ b
      · have hb := mem_range.mp (hsub (mem_Icc.mpr ⟨hab, le_rfl⟩))
        let n := b + 1 - a
        have hn : 0 < n := by dsimp [n]; omega
        have he : a+n = b+1 := by dsimp [n]; omega
        have hi : Icc a b = Ico a (a+n) := by
          ext t
          simp only [mem_Icc, mem_Ico]
          omega
        have hcard : (Icc a b).card = n := by rw [Nat.card_Icc]
        have hl := event_interval_coefficient h B hB δc δg δl δa δe hm
          hL hK hT hc ω hω a n (by omega) hn k
        unfold intervalRegret at hl
        rw [← hi] at hl
        simpa only [hcard] using hl
      · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty, card_empty,
          Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero, le_refl]
    have hbudget := event_global_budget h B hB δc δg δl δa δe hm hT0 ω hω
    have hp := SwitchingRuns.all_intervals_to_actual_path N path
      (fun t k => h.physical t k ω) (fun t => h.physical t (h.action t ω) ω)
      (fun t => actualLedger h B (CNDNet.paperLc (Fin K) (N+1) δc) hB hm t ω)
      (publicCoefficient d K (N+1) B D δa δe)
      (globalBudget h B (CNDNet.paperLc (Fin K) (N+1) δc) hB hm (N+1) δg ω)
      (publicCoefficient_nonneg h B hB d K (N+1) δa δe) hlocal
      (by simpa only [CNDPayment.intervalSum, Nat.zero_add] using hbudget)
    simpa only [pathRegret, switchCount, Nat.add_sub_cancel] using hp

/-- The three original conclusions, on one sample point. The final model has
only its original primitive input fields and its original two M1 laws. -/
def CorrectedConclusions (ω : Ω) : Prop :=
  (∀ u n : ℕ, u+n ≤ T → 0 < n → ∀ k : Fin K,
    intervalRegret h u n k ω ≤
      32 * (B + 2 * D) * Real.sqrt ((n : ℝ) * CNDProd.logExperts d K) +
      (B + 2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((T : ℝ)^2 / δa)) +
      (2 * D) * Real.sqrt (2 * (n : ℝ) * Real.log ((K : ℝ) * (T : ℝ)^2 / δe)) +
      CNDPayment.intervalSum (actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm) u n ω) ∧
  (∀ u n : ℕ, u+n ≤ T → 0 < n →
    CNDPayment.intervalSum (actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm) u n ω ≤
      exactPaymentEnvelope h B (CNDNet.paperLc (Fin K) T δc) hB hm T u n δg δl ω) ∧
  (∀ path : ℕ → Fin K, pathRegret h T path ω ≤
    publicCoefficient d K T B D δa δe *
      Real.sqrt ((T : ℝ) * ((switchCount T path + 1 : ℕ) : ℝ)) +
    globalBudget h B (CNDNet.paperLc (Fin K) T δc) hB hm T δg ω) ∧
  (∀ P : Intervals.Partition (range T),
    (∑ j ∈ P.labels, ∑ t ∈ P.block j,
      actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm t ω) =
    CNDPayment.intervalSum (actualLedger h B (CNDNet.paperLc (Fin K) T δc) hB hm) 0 T ω)

/-- End-to-end equations (27), (28), and (29). The single good event is
constructed from the corrected run; arbitrary post-hoc paths cost no budget. -/
theorem corrected_bounded_main (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    {δ : ℝ} (hδc : 0 < δc) (hδg : 0 < δg) (hδl : 0 < δl)
    (hδa : 0 < δa) (hδe : 0 < δe) (hδ : δ < 1)
    (hδsum : δc + δg + δl + δa + δe ≤ δ) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δ ∧
      ∀ ω ∈ G, CorrectedConclusions h B hB δc δg δl δa δe hm ω := by
  have hL : 0 ≤ CNDNet.paperLc (Fin K) T δc :=
    le_trans (by norm_num) (CNDNet.paper_Lc_budget (ι := Fin K) T hδc (by linarith)).1
  obtain ⟨G,hG,hprob,hgood⟩ := CNDHorizon.CorrectedEvents.corrected_run_main_event h B hB
    hK hT0 hT hc hδc (by linarith) hδg hδl hδa (by linarith) hδe (by linarith) hm
  refine ⟨G,hG,hprob.trans hδsum,?_⟩
  intro ω hω
  have hg := hgood ω hω
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact event_interval_physical h B hB δc δg δl δa δe hm hL hK hT hc ω hg
  · exact event_payment_exact h B hB δc δg δl δa δe hm ω hg
  · exact event_posthoc_path h B hB δc δg δl δa δe hm hL hK hT0 hT hc ω hg
  · intro P
    exact ledger_partition_exact h B (CNDNet.paperLc (Fin K) T δc) hB hm T P ω

end EventConsequences

/-- Original paper depth; no extra horizon or tree-depth hypothesis. -/
theorem paper_depth_corrected_main
    (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δg δl δa δe : ℝ)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (K := K) (R + M + D) (CNDNet.paperLc (Fin K) T δc) R (B + 2 * D)
        h.R_nonneg (public_width_nonneg h hB))
      (treeData (Nat.clog 2 T) K (B + 2 * D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T)
    (hc : ∀ t < T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    {δ : ℝ} (hδc : 0 < δc) (hδg : 0 < δg) (hδl : 0 < δl)
    (hδa : 0 < δa) (hδe : 0 < δe) (hδ : δ < 1)
    (hδsum : δc + δg + δl + δa + δe ≤ δ) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δ ∧
      ∀ ω ∈ G, CorrectedConclusions h B hB δc δg δl δa δe hm ω := by
  exact corrected_bounded_main h B hB δc δg δl δa δe hm hK hT0
    (CNDProd.padded_horizon T) hc hδc hδg hδl hδa hδe hδ hδsum

end Part2.CNDHorizon.CorrectedMain
end

noncomputable section
open MeasureTheory Finset
open scoped BigOperators
set_option maxHeartbeats 4800000
namespace Part2.CNDHorizon.CorrectedPseudo
open CNDProcess CorrectedPublic CorrectedPhysical CorrectedConfidence CorrectedMain
open CNDPhysicalRegret
variable {d K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {θ : Fin K → ℝ} {R M D : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]


/-- Add just the pseudo-regret encoding event to any confidence event. -/
theorem extend_event (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δe : ℝ)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hc0 : 0 < δc) (hc1 : δc < 1) (he0 : 0 < δe) (he1 : δe < 1)
    (C : Set Ω) {δ₀ : ℝ} (hC : μ.real Cᶜ ≤ δ₀)
    (cover : ∀ ω ∈ C, ∀ n ≤ T, ∀ i j : Fin K,
      |(θ i - actualCenter d h (public_width_nonneg h hB) (CNDNet.paperLc (Fin K) T δc) n ω i) -
        (θ j - actualCenter d h (public_width_nonneg h hB) (CNDNet.paperLc (Fin K) T δc) n ω j)| ≤
          actualRadius d h (public_width_nonneg h hB) (CNDNet.paperLc (Fin K) T δc) n ω i j) :
    let m := CNDHorizon.Corrected.actualM1Model (d:=d) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δ₀+δe ∧ ∀ ω ∈ G, ω ∈ C ∧ ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω := by
  intro m
  let L := CNDNet.paperLc (Fin K) T δc
  have hL : 0 ≤ L := le_trans (by norm_num) (CNDNet.paper_Lc_budget (ι:=Fin K) T hc0 hc1.le).1
  let bad := {ω | ∃ k : Fin K, ∃ u n : ℕ, u+n ≤ T ∧ 0<n ∧
    2*D*Real.sqrt (2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) <
      CNDPayment.intervalSum (CNDPayment.pseudoNoise m k) u n ω}
  have hbad : μ.real bad ≤ δe := by
    simpa only [bad,Fintype.card_fin] using CNDPayment.pseudo_all_intervals_delta m T he0 he1
  let E := toMeasurable μ (Cᶜ ∪ bad)
  refine ⟨Eᶜ,(measurableSet_toMeasurable μ _).compl, ?_,?_⟩
  · have ht := (measureReal_union_le Cᶜ bad).trans (add_le_add hC hbad)
    simpa only [E,compl_compl,measureReal_def,measure_toMeasurable] using ht
  intro ω hω
  have hout : ω ∉ Cᶜ ∪ bad := fun ht => hω (subset_toMeasurable μ _ ht)
  have good : ω ∈ C := by by_contra hnot; exact hout (.inl hnot)
  refine ⟨good, ?_⟩
  intro path
  let a := fun t => actualCenter d h (public_width_nonneg h hB) L t ω
  let r := fun t => actualRadius d h (public_width_nonneg h hB) L t ω
  let p := fun t i => m.p t i ω
  let c := fun t i => h.publicCost t i ω
  let e := fun t i => h.error t i ω
  let z := fun t => h.drift t ω
  have hd := h.D_nonneg
  have hg : ∑ t ∈ range T, gamma (r t) (p t) ≤ actualBudgetQ h B L hB hm 0 T ω := by
    have hq := CNDPayment.actual_gamma_budget m _ CNDInformation.canonicalChart_is_tangentChart
      (R+M+D) L (by linarith [h.R_nonneg,h.M_nonneg]) hL 0 T ω
    refine le_trans (le_of_eq ?_) hq
    simp only [CNDPayment.intervalSum,zero_add]
    apply sum_congr rfl
    intro t ht
    unfold r
    rw [actualRadius_eq_actualModelRadius d h (public_width_nonneg h hB) L μ hm t
      (mem_range.mp ht).le ω]
    simp only [gamma,CNDPayment.predictableGamma,CNDPayment.gamma,
      CNDPayment.rowMean,CNDPayment.actualRadius,p,mul_sum,mul_assoc]
    rfl
  have hpair (t : ℕ) (ht : t<T) (i j : Fin K) :
      |(θ i-θ j)-(a t i-a t j)| ≤ r t i j + 0 := by
    rw [add_zero,show (θ i-θ j)-(a t i-a t j) = (θ i-a t i)-(θ j-a t j) by ring]
    exact cover ω good t ht.le i j
  let U := 2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))
  let A := 32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K)
  have hu : 0 ≤ U := by unfold U; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  have localize (f : ℕ → ℝ) (v : ℝ)
      (hf : ∀ u n : ℕ, u+n ≤ T → 0<n →
        (∑ t ∈ Ico u (u+n), f t) ≤ v * Real.sqrt (n:ℝ)) :
      ∀ l u, Icc l u ⊆ range T → (∑ t ∈ Icc l u, f t) ≤ v*Real.sqrt ((Icc l u).card:ℝ) := by
    intro l u sub
    by_cases hh : l ≤ u
    · have ht := mem_range.mp (sub (mem_Icc.mpr ⟨hh,le_rfl⟩))
      have hi : Icc l u = Ico l (l+(u+1-l)) := by
        ext t; simp only [mem_Icc,mem_Ico]; omega
      rw [Nat.card_Icc,hi]
      exact hf l _ (by omega) (by omega)
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hh)]
  have hp (k : Fin K) := localize
    (fun t => avg (p t) (surrogate (a t) (p t) (c t) (e t) (r t)) -
      surrogate (a t) (p t) (c t) (e t) (r t) k) A (by
    intro u n hn _
    have hh := actual_proxy_interval_le h B L hB hm hL hK hT hc u n hn k ω
    refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
    · apply sum_congr rfl
      intro t ht
      have heq : surrogate (a t) (p t) (c t) (e t) (r t) =
          fun i => actualPublicLoss (d:=d) h B L hB t i ω :=
        funext (actual_surrogate_eq_loss h B L hB hm t ((mem_Ico.mp ht).2.trans_le hn) ω)
      simp only [heq]; rfl
    · unfold A; rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ n)]; ring)
  have he (k : Fin K) := localize
    (fun t => avg (p t) (fun _ => 0) - 0 + e t k - avg (p t) (e t)) U (by
    intro u n hn hpos
    have hz : CNDPayment.intervalSum (CNDPayment.pseudoNoise m k) u n ω ≤
        2*D*Real.sqrt (2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) :=
      le_of_not_gt fun ht => hout (.inr ⟨k,u,n,hn,hpos,ht⟩)
    rw [← sum_Ico_eq_intervalSum] at hz
    refine le_trans (le_of_eq ?_) (hz.trans (le_of_eq ?_))
    · apply sum_congr rfl
      intro t ht
      have hi := (mem_Ico.mp ht).2.trans_le hn
      simp only [avg,mul_zero,sum_const_zero,sub_zero,zero_add,e,p,CNDPayment.pseudoNoise,
        m,CNDHorizon.Corrected.actualM1Model,CNDHorizon.Corrected.model,Primitive.stopped,
        CNDHorizon.Corrected.primitive,if_pos hi]
    · unfold U
      rw [show 2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δe) =
        (n:ℝ)*(2*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) by ring,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ n)]
      ring)
  cases T with
  | zero => omega
  | succ n =>
    have res := PseudoTracking.path_bound n θ a p c e (fun _ _ => 0) r z (fun _ => 0) A U _
      ha hu (fun t _ => m.p_nonneg t ω) (fun t _ => m.p_sum t ω)
      (fun t ht => hpair t (Nat.lt_succ_of_le ht))
      (fun l u hs k => hp k l u hs) (fun l u hs k => he k l u hs) hg path
    simp only [sum_const_zero,add_zero,CNDPhysicalRegret.avg,CNDPhysicalRegret.physical] at res
    exact res

/-- Equation (34) alone requires only the confidence and pseudo encoding budgets. -/
theorem dynamic (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δe : ℝ)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hc0 : 0 < δc) (hc1 : δc < 1) (he0 : 0 < δe) (he1 : δe < 1) :
    let m := CNDHorizon.Corrected.actualM1Model (d:=d) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δe ∧ ∀ ω ∈ G, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω := by
  obtain ⟨C,hC,cover⟩ := actual_center_confidence_event d h (public_width_nonneg h hB)
    μ T hT0 hK hc0 hc1.le hm
  obtain ⟨G,hG,hp,hg⟩ := extend_event h B hB δc δe hm hK hT0 hT hc hc0 hc1 he0 he1 C hC cover
  exact ⟨G,hG,hp,fun ω hω => (hg ω hω).2⟩

/-- Simultaneous realized and pseudo regret. No second charge for confidence. -/
theorem joint (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δg δl δa δd δe : ℝ)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    {δ : ℝ} (hc0 : 0 < δc) (hg0 : 0 < δg) (hl0 : 0 < δl)
    (ha0 : 0 < δa) (hd0 : 0 < δd) (he0 : 0 < δe)
    (hδ : δ < 1) (hs : δc + δg + δl + δa + δd + δe ≤ δ) :
    let m := CNDHorizon.Corrected.actualM1Model (d:=d) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δ ∧ ∀ ω ∈ G,
      CorrectedConclusions h B hB δc δg δl δa δd hm ω ∧ ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω := by
  have hL : 0 ≤ CNDNet.paperLc (Fin K) T δc :=
    le_trans (by norm_num) (CNDNet.paper_Lc_budget (ι := Fin K) T hc0 (by linarith)).1
  obtain ⟨C,_,hC,hgood⟩ := CorrectedEvents.corrected_run_main_event h B hB
    hK hT0 hT hc hc0 (by linarith) hg0 hl0 ha0 (by linarith) hd0 (by linarith) hm
  obtain ⟨G,hG,hp,hg⟩ := extend_event h B hB δc δe hm hK hT0 hT hc hc0 (by linarith)
    he0 (by linarith) C hC (fun ω hω => (hgood ω hω).1)
  refine ⟨G,hG,hp.trans hs,?_⟩
  intro ω hω
  obtain ⟨hmem,hpath⟩ := hg ω hω
  have ev := hgood ω hmem
  refine ⟨⟨?_,?_,?_,?_⟩, hpath⟩
  · exact event_interval_physical h B hB δc δg δl δa δd hm hL hK hT hc ω ev
  · exact event_payment_exact h B hB δc δg δl δa δd hm ω ev
  · exact event_posthoc_path h B hB δc δg δl δa δd hm hL hK hT0 hT hc ω ev
  · exact fun P => ledger_partition_exact h B (CNDNet.paperLc (Fin K) T δc) hB hm T P ω

/-- Appendix M.2 with the original padded tree depth. -/
theorem paper_depth_joint (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δg δl δa δd δe : ℝ)
    (hm : CNDHorizon.Corrected.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData (Nat.clog 2 T) K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    {δ : ℝ} (hc0 : 0 < δc) (hg0 : 0 < δg) (hl0 : 0 < δl)
    (ha0 : 0 < δa) (hd0 : 0 < δd) (he0 : 0 < δe)
    (hδ : δ < 1) (hs : δc + δg + δl + δa + δd + δe ≤ δ) :
    let m := CNDHorizon.Corrected.actualM1Model (d:=Nat.clog 2 T) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δ ∧ ∀ ω ∈ G,
      CorrectedConclusions h B hB δc δg δl δa δd hm ω ∧ ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts (Nat.clog 2 T) K) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω := by
  exact joint h B hB δc δg δl δa δd δe hm hK hT0 (CNDProd.padded_horizon T)
    hc hc0 hg0 hl0 ha0 hd0 he0 hδ hs

end Part2.CNDHorizon.CorrectedPseudo
end
