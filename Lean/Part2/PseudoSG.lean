import staging.cnd20261026.«fix-bounded-sg».SGFinal
import Part2.PseudoSGNoise
import Part2.PseudoTracking

noncomputable section
open MeasureTheory Finset
open scoped BigOperators NNReal
set_option maxHeartbeats 4800000
namespace Part2.CNDHorizon.PseudoSG
open CNDProcess CNDProcess.SG SGMain
open CNDPhysicalRegret
variable {d K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {θ : Fin K → ℝ} {R M D : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {σ σe : ℝ}
theorem dynamic (ν : ℝ≥0) (hν : (ν:ℝ)^2=σ^2+σe^2) (h : Inputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δe : ℝ)
    (hm : CNDHorizon.SG.Laws
      (maps (K := K) ν (CNDNet.paperLc (Fin K) T δc) R M (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B+2*D) R) h μ σ σe T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hc0 : 0 < δc) (hc1 : δc < 1) (he0 : 0 < δe) (he1 : δe < 1) :
    let m := CNDHorizon.SG.actualModel h ν (CNDNet.paperLc (Fin K) T δc) (B+2*D) (public_width_nonneg h hB) hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δe ∧ ∀ ω ∈ G, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
        2*(ν:ℝ)*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      actualBudgetQ ν h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω := by
  intro m
  let L := CNDNet.paperLc (Fin K) T δc
  have hL : 0 ≤ L := le_trans (by norm_num) (CNDNet.paper_Lc_budget (ι:=Fin K) T hc0 hc1.le).1
  obtain ⟨C,hC,cover⟩ := center_confidence_event (d:=d) h ν hν (public_width_nonneg h hB)
    T hT0 hK hc0 hc1.le hm
  let bad := {ω | ∃ k : Fin K, ∃ u n : ℕ, u+n ≤ T ∧ 0<n ∧
    2*(ν:ℝ)*Real.sqrt (2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) <
      CNDPayment.intervalSum (CNDSGMain.pseudoDifference m k) u n ω}
  have hbad : μ.real bad ≤ δe := by
    simpa only [bad,Fintype.card_fin] using CNDSGMain.pseudo_all_intervals_delta m ν hν T he0 he1
  let E := toMeasurable μ (Cᶜ ∪ bad)
  refine ⟨Eᶜ,(measurableSet_toMeasurable μ _).compl, ?_,?_⟩
  · have ht := (measureReal_union_le Cᶜ bad).trans (add_le_add hC hbad)
    simpa only [E,compl_compl,measureReal_def,measure_toMeasurable] using ht
  intro ω hω path
  have hout : ω ∉ Cᶜ ∪ bad := fun ht => hω (subset_toMeasurable μ _ ht)
  have good : ω ∈ C := by by_contra hnot; exact hout (.inl hnot)
  let a := fun t => center (d:=d) h ν L (public_width_nonneg h hB) t ω
  let r := fun t => SGMain.radius (d:=d) h ν L (public_width_nonneg h hB) t ω
  let p := fun t i => m.p t i ω
  let c := fun t i => h.publicCost t i ω
  let ξ := fun t => h.noise t ω
  let e := fun t i => h.error t i ω
  let z := fun t => h.drift t ω
  have hd := h.D_nonneg
  have hg : ∑ t ∈ range T, gamma (r t) (p t) ≤ actualBudgetQ ν h B L hB hm 0 T ω := by
    have hq := CNDPayment.actual_gamma_budget (shadow ν h B L hB hm) _ CNDInformation.canonicalChart_is_tangentChart
      (R+M+(ν:ℝ)) (4*L) (by linarith [h.R_nonneg,h.M_nonneg,ν.coe_nonneg]) (by positivity) 0 T ω
    refine le_trans (le_of_eq ?_) hq
    simp only [CNDPayment.intervalSum,zero_add]
    apply sum_congr rfl
    intro t ht
    unfold r
    rw [radius_eq_model (d:=d) h ν L (public_width_nonneg h hB) hm t
      (mem_range.mp ht).le ω]
    simp only [gamma,CNDPayment.predictableGamma,CNDPayment.gamma,
      CNDPayment.rowMean,CNDPayment.actualRadius,p,mul_sum,mul_assoc]
    rfl
  have hpair (t : ℕ) (ht : t<T) (i j : Fin K) :
      |(θ i-θ j)-(a t i-a t j)| ≤ r t i j + 0 := by
    rw [add_zero,show (θ i-θ j)-(a t i-a t j) = (θ i-a t i)-(θ j-a t j) by ring]
    exact cover ω good t ht.le i j
  let U := 2*(ν:ℝ)*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))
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
    have hh := actual_proxy_interval_le ν h B L hB hm hL hK hT hc u n hn k ω
    refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
    · apply sum_congr rfl
      intro t ht
      have heq : surrogate (a t) (p t) (c t) (e t) (r t) =
          fun i => actualPublicLoss (d:=d) ν h B L hB t i ω :=
        funext (actual_surrogate_eq_loss ν h B L hB hm t ((mem_Ico.mp ht).2.trans_le hn) ω)
      simp only [heq]; rfl
    · unfold A; rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ n)]; ring)
  have he (k : Fin K) := localize
    (fun t => avg (p t) (ξ t) - ξ t k + e t k - avg (p t) (e t)) U (by
    intro u n hn hpos
    have hz : CNDPayment.intervalSum (CNDSGMain.pseudoDifference m k) u n ω ≤
        2*(ν:ℝ)*Real.sqrt (2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) :=
      le_of_not_gt fun ht => hout (.inr ⟨k,u,n,hn,hpos,ht⟩)
    rw [← sum_Ico_eq_intervalSum] at hz
    refine le_trans (le_of_eq ?_) (hz.trans (le_of_eq ?_))
    · apply sum_congr rfl
      intro t ht
      have hi := (mem_Ico.mp ht).2.trans_le hn
      unfold CNDSGMain.pseudoDifference
      have heq (i : Fin K) : m.combinedNoise t i ω = ξ t i - e t i := by
        simp only [m,ξ,e,CNDProbability.SGModel.combinedNoise,CNDHorizon.SG.actualModel,
          CNDHorizon.SG.model,CNDHorizon.SG.publicShadow,Primitive.stopped,CNDHorizon.SG.primitive,if_pos hi]
      simp_rw [heq]
      simp only [mul_sub,sum_sub_distrib,← sum_mul,m.p_sum,one_mul,avg,p]
      ring
    · unfold U
      rw [show 2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δe) =
        (n:ℝ)*(2*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) by ring,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ n)]
      ring)
  cases T with
  | zero => omega
  | succ n =>
    have res := PseudoTracking.path_bound n θ a p c e ξ r z (fun _ => 0) A U _
      ha hu (fun t _ => m.p_nonneg t ω) (fun t _ => m.p_sum t ω)
      (fun t ht => hpair t (Nat.lt_succ_of_le ht))
      (fun l u hs k => hp k l u hs) (fun l u hs k => he k l u hs) hg path
    simp only [sum_const_zero,add_zero,CNDPhysicalRegret.avg,CNDPhysicalRegret.physical] at res
    exact res
end Part2.CNDHorizon.PseudoSG
