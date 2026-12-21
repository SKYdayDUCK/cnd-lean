import Part2.PseudoExp
import Part2.PseudoSGNoise

noncomputable section
open MeasureTheory Finset
open scoped BigOperators NNReal
set_option maxHeartbeats 4800000
namespace Part2.PseudoExpSG
open CNDHorizon ExponentialComposition ExponentialSGFinite ExponentialSublinear
variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {θ : ι → ℝ} {R M D W σ σe : ℝ}

omit [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] in
theorem step (m : CNDProbability.SGModel ℱ μ θ R M D σ σe)
    (a : ℕ → ι → Ω → ℝ) (r : ℕ → ι → ι → Ω → ℝ)
    (t : ℕ) (ω : Ω) (k : ι) :
    (∑ i, m.p t i ω * ExponentialSGPhysical.physical m t i ω) -
      ExponentialSGPhysical.physical m t k ω ≤
    ExponentialPhysical.proxyRegret m.toM1Model a r k t ω + CNDSGMain.pseudoDifference m k t ω +
      (CNDPayment.predictableGamma m.toM1Model r t ω + ExponentialGap.gap (θ := θ) a r t ω) := by
  have hb := PseudoExp.bounded_step m.toM1Model a r t ω k
  unfold CNDPayment.pseudoNoise at hb
  simp only [ExponentialSGPhysical.physical,CNDSGMain.pseudoDifference,
    CNDProbability.SGModel.combinedNoise,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,m.p_sum,one_mul]
  linarith only [hb]

variable {K T pieces : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
  {θ' : Fin K → ℝ}

/-- The pure exponential rule, with the exact all-path constants of K2 under C0. -/
theorem dynamic (h : SGInputs ℱ θ' R M D T) (ν : ℝ≥0) (hW : 0 < W)
    (c : ExponentialGeometry.Config (K := K) (E := E) T R W)
    (δc δn : ℝ) (hm : Protocol h ν (4*CNDNet.paperLc (Fin K) T δc) hW.le c
      (μ := μ) (σ := σ) (σe := σe))
    (hs : Schedule (trajectory h ν (4*CNDNet.paperLc (Fin K) T δc) hW.le c) T W pieces)
    (hν : (ν:ℝ)^2=σ^2+σe^2) (hK : 2 ≤ K) (hT : 1 ≤ T)
    (hc : c.confidence_scale = 1) (hr : c.radius_scale = 1)
    (hb : ∀ t<T, ∀ ω i j, h.broadcast t ω j - h.broadcast t ω i ≤ W)
    (hc0 : 0 < δc) (hc1 : δc < 1) (hn0 : 0 < δn) (hn1 : δn < 1) :
    let L := 4*CNDNet.paperLc (Fin K) T δc
    let m := model h ν L hW.le c hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δn ∧ ∀ ω ∈ G, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      ((switchCount T path+1:ℕ):ℝ) * (pieces:ℝ) * expertCost T (Fintype.card E) W +
      2*(ν:ℝ)*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δn)) *
        Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      CNDPayment.actualQ m.toM1Model (CNDInformation.canonicalChart (Fin K))
        (R+M+(ν:ℝ)) L 0 T ω := by
  intro L m
  have hL : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans (by norm_num) (CNDNet.paper_Lc_budget (ι:=Fin K) T hc0 hc1.le).1)
  let a := center h ν L hW.le c
  let r := radius h ν L hW.le c
  let v := trajectory h ν L hW.le c
  have hv := compositionLaws h ν L hW.le c hm hL hW hb
  obtain ⟨C,hC,cover⟩ := center_confidence_event h ν hW.le c hc0 hc1.le hν hT hK hc hr hm
  let bad := {ω | ∃ k : Fin K, ∃ u n : ℕ, u+n ≤ T ∧ 0<n ∧
    2*(ν:ℝ)*Real.sqrt (2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δn)) <
      CNDPayment.intervalSum (CNDSGMain.pseudoDifference m k) u n ω}
  have hbad : μ.real bad ≤ δn := by
    simpa only [bad,Fintype.card_fin] using CNDSGMain.pseudo_all_intervals_delta m ν hν T hn0 hn1
  let F := toMeasurable μ (Cᶜ ∪ bad)
  refine ⟨Fᶜ,(measurableSet_toMeasurable μ _).compl, ?_,?_⟩
  · have ht := (measureReal_union_le Cᶜ bad).trans (add_le_add hC hbad)
    simpa only [F,compl_compl,measureReal_def,measure_toMeasurable] using ht
  intro ω hω path
  have hout : ω ∉ Cᶜ ∪ bad := fun ht => hω (subset_toMeasurable μ _ ht)
  have good : ω ∈ C := by by_contra hnot; exact hout (.inl hnot)
  let U := 2*(ν:ℝ)*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δn))
  let loss := fun t k => (∑ i, m.p t i ω * h.physical t i ω) - h.physical t k ω
  let priv := fun t => CNDPayment.predictableGamma m.toM1Model r t ω
  have hi := PseudoExp.path_sum m.toM1Model a r v hv hT ω loss
      (CNDSGMain.pseudoDifference m) priv U (by unfold U; positivity) (by
    intro t ht k
    have hzero : ExponentialGap.gap (θ:=θ') a r t ω = 0 :=
      (ExponentialGap.epsilon_eq_zero_iff _ _ _).mpr (cover ω good t ht)
    have heq (i : Fin K) : ExponentialSGPhysical.physical m t i ω = h.physical t i ω :=
      physical_before h ν L hW.le c hm ht i ω
    have hh := step m a r t ω k
    simp_rw [heq,hzero,add_zero] at hh
    exact hh) (by
    intro k u n hn hp
    have hz : CNDPayment.intervalSum (CNDSGMain.pseudoDifference m k) u n ω ≤
        2*(ν:ℝ)*Real.sqrt (2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δn)) :=
      le_of_not_gt fun ht => hout (.inr ⟨k,u,n,hn,hp,ht⟩)
    refine hz.trans (le_of_eq ?_)
    unfold U
    rw [show 2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δn) =
        (n:ℝ)*(2*Real.log ((K:ℝ)*(T:ℝ)^2/δn)) by ring,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ n)]
    ring) path
  refine hi.trans (add_le_add (add_le_add (path_envelope_le hv hT hW hs path ω) le_rfl) ?_)
  have hq := CNDPayment.actual_gamma_budget m.toM1Model _ CNDInformation.canonicalChart_is_tangentChart
    (R+M+(ν:ℝ)) L (by linarith [h.R_nonneg,h.M_nonneg,ν.coe_nonneg]) hL 0 T ω
  refine le_trans ?_ hq
  simp only [CNDPayment.intervalSum,zero_add]
  apply sum_le_sum
  intro t _
  simp only [priv,CNDPayment.predictableGamma,CNDPayment.gamma,CNDPayment.rowMean]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (m.p_nonneg t ω i)
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (radius_le_canonical h ν L hW.le c hm hL hr.le t i j ω)
    (m.p_nonneg t ω j)

end Part2.PseudoExpSG
