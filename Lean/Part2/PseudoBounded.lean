import staging.cnd20261026.«fix-bounded-sg».BoundedFinal
import Part2.PseudoNoise
import Part2.PseudoTracking

noncomputable section
open MeasureTheory Finset
open scoped BigOperators
set_option maxHeartbeats 4800000
namespace Part2.CNDHorizon.PseudoBounded
open CNDProcess BoundedPublic BoundedPhysical BoundedConfidence BoundedMain
open CNDPhysicalRegret
variable {d K T : ℕ} [Nonempty (Fin K)] [MeasurableSpace (Fin K)]
  [MeasurableSingletonClass (Fin K)] {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {ℱ : Filtration ℕ m₀} {θ : Fin K → ℝ} {R M D : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem joint (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δe : ℝ)
    (hm : CNDHorizon.Bounded.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hc0 : 0 < δc) (hc1 : δc < 1) (he0 : 0 < δe) (he1 : δe < 1) :
    let m := CNDHorizon.Bounded.actualM1Model (d:=d) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δe ∧ ∀ ω ∈ G,
      (∀ u n : ℕ, u+n ≤ T → 0 < n → ∀ k : Fin K,
        (∑ t ∈ Ico u (u+n), ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t k ω)) ≤
        (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
          2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) * Real.sqrt (n:ℝ) +
        actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm u n ω) ∧
      ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      min (actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω) ((4*R/CNDPhysical.c0)*(T:ℝ)) := by
  intro m
  let L := CNDNet.paperLc (Fin K) T δc
  have hL : 0 ≤ L := le_trans (by norm_num) (CNDNet.paper_Lc_budget (ι:=Fin K) T hc0 hc1.le).1
  obtain ⟨C,hC,cover⟩ := actual_center_confidence_event d h (public_width_nonneg h hB)
    μ T hT0 hK hc0 hc1.le hm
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
  have hcap : ∑ t ∈ range T, gamma (r t) (p t) ≤ (4*R/CNDPhysical.c0)*(T:ℝ) := by
    let C := 4*R/CNDPhysical.c0
    have hpos : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) h.R_nonneg) CNDPhysical.c0_pos.le
    have hm' (t : ℕ) : ∑ i, p t i * C = C := by rw [← sum_mul,show ∑ i, p t i = 1 from m.p_sum t ω,one_mul]
    calc
      _ ≤ ∑ _ ∈ range T, C := by
        apply sum_le_sum
        intro t ht
        unfold r
        rw [actualRadius_eq_actualModelRadius d h (public_width_nonneg h hB) L μ hm t
          (mem_range.mp ht).le ω]
        simp only [gamma,mul_assoc]
        refine le_trans ?_ (hm' t).le
        apply sum_le_sum
        intro i _
        simp only [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (m.p_nonneg t ω i)
        refine le_trans ?_ (hm' t).le
        apply sum_le_sum
        intro j _
        have hr := (CNDPayment.actualRadius_bounds m (R+M+D) L
          (by linarith [h.R_nonneg,h.M_nonneg]) hL t i j ω).2
        exact mul_le_mul_of_nonneg_left (hr.trans (half_le_self hpos)) (m.p_nonneg t ω j)
      _ = _ := by simp [C,mul_comm]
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
        m,CNDHorizon.Bounded.actualM1Model,CNDHorizon.Bounded.model,Primitive.stopped,
        CNDHorizon.Bounded.primitive,if_pos hi]
    · unfold U
      rw [show 2*(n:ℝ)*Real.log ((K:ℝ)*(T:ℝ)^2/δe) =
        (n:ℝ)*(2*Real.log ((K:ℝ)*(T:ℝ)^2/δe)) by ring,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ n)]
      ring)
  constructor
  · intro u n hsub hn k
    have hi : Icc u (u+n-1) = Ico u (u+n) := by
      ext t; simp only [mem_Icc,mem_Ico]; omega
    have sub : Icc u (u+n-1) ⊆ range T := by
      rw [hi]; exact fun _ ht => mem_range.mpr ((mem_Ico.mp ht).2.trans_le hsub)
    have hp' := hp k _ _ sub
    have he' := he k _ _ sub
    have hcard : (Icc u (u+n-1)).card = n := by rw [Nat.card_Icc]; omega
    rw [hcard,hi] at hp'
    rw [hcard,hi] at he'
    have hq := CNDPayment.actual_gamma_budget m _ CNDInformation.canonicalChart_is_tangentChart
      (R+M+D) L (by linarith [h.R_nonneg,h.M_nonneg]) hL u n ω
    rw [← sum_Ico_eq_intervalSum] at hq
    let loss := fun t => surrogate (a t) (p t) (c t) (e t) (r t)
    calc
      _ ≤ ∑ t ∈ Ico u (u+n), ((avg (p t) (loss t) - loss t k) +
          (avg (p t) (fun _ => 0) - 0 + e t k - avg (p t) (e t)) +
          CNDPayment.predictableGamma m (CNDPayment.actualRadius m (R+M+D) L) t ω) := by
        apply sum_le_sum
        intro t ht
        have htT := (mem_Ico.mp ht).2.trans_le hsub
        have hgam : gamma (r t) (p t) =
            CNDPayment.predictableGamma m (CNDPayment.actualRadius m (R+M+D) L) t ω := by
          unfold r
          rw [actualRadius_eq_actualModelRadius d h (public_width_nonneg h hB) L μ hm t htT.le ω]
          simp only [gamma,CNDPayment.predictableGamma,CNDPayment.gamma,
            CNDPayment.rowMean,CNDPayment.actualRadius,p,mul_sum,mul_assoc]
          rfl
        rw [← hgam]
        have hid := PseudoTracking.identity θ (a t) (p t) (c t) (e t) (fun _ => 0)
          (r t) (z t) (m.p_sum t ω) k
        change avg (p t) (fun i => c t i + θ i + z t) - (c t k + θ k + z t) ≤ _
        unfold loss
        simp only [avg,physical,add_zero] at hid ⊢
        linarith only [hid,PseudoTracking.excess θ (a t) (p t) (r t) 0
          (m.p_nonneg t ω) (m.p_sum t ω) (hpair t htT) k]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,add_mul]
        exact add_le_add (add_le_add hp' he') hq
  intro path
  cases T with
  | zero => omega
  | succ n =>
    have res := PseudoTracking.path_bound n θ a p c e (fun _ _ => 0) r z (fun _ => 0) A U _
      ha hu (fun t _ => m.p_nonneg t ω) (fun t _ => m.p_sum t ω)
      (fun t ht => hpair t (Nat.lt_succ_of_le ht))
      (fun l u hs k => hp k l u hs) (fun l u hs k => he k l u hs) (le_min hg hcap) path
    simp only [sum_const_zero,add_zero,CNDPhysicalRegret.avg,CNDPhysicalRegret.physical] at res
    exact res

theorem capped (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δe : ℝ)
    (hm : CNDHorizon.Bounded.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hc0 : 0 < δc) (hc1 : δc < 1) (he0 : 0 < δe) (he1 : δe < 1) :
    let m := CNDHorizon.Bounded.actualM1Model (d:=d) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δe ∧ ∀ ω ∈ G, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      min (actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω) ((4*R/CNDPhysical.c0)*(T:ℝ)) := by
  intro m
  obtain ⟨G,hG,hprob,hgood⟩ := joint h B hB δc δe hm hK hT0 hT hc hc0 hc1 he0 he1
  exact ⟨G,hG,hprob,fun ω hw => (hgood ω hw).2⟩

theorem dynamic (h : PotentialInputs ℱ θ R M D) (B : ℝ) (hB : 0 ≤ B)
    (δc δe : ℝ)
    (hm : CNDHorizon.Bounded.Laws
      (concreteMaps (K := K) (R+M+D) (CNDNet.paperLc (Fin K) T δc) R (B+2*D)
        h.R_nonneg (public_width_nonneg h hB)) (treeData d K (B+2*D) R) h μ T)
    (hK : 2 ≤ K) (hT0 : 1 ≤ T) (hT : T ≤ 2^d)
    (hc : ∀ t<T, ∀ ω i j, h.publicCost t j ω - h.publicCost t i ω ≤ B)
    (hc0 : 0 < δc) (hc1 : δc < 1) (he0 : 0 < δe) (he1 : δe < 1) :
    let m := CNDHorizon.Bounded.actualM1Model (d:=d) h (public_width_nonneg h hB) μ hm
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δc+δe ∧ ∀ ω ∈ G, ∀ path : ℕ → Fin K,
      (∑ t ∈ range T, ((∑ i, m.p t i ω * h.physical t i ω) - h.physical t (path t) ω)) ≤
      (32*(B+2*D)*Real.sqrt (CNDProd.logExperts d K) +
        2*D*Real.sqrt (2*Real.log ((K:ℝ)*(T:ℝ)^2/δe))) *
      Real.sqrt ((T:ℝ)*((switchCount T path+1:ℕ):ℝ)) +
      actualBudgetQ h B (CNDNet.paperLc (Fin K) T δc) hB hm 0 T ω := by
  intro m
  obtain ⟨G,hG,hprob,hgood⟩ := capped h B hB δc δe hm hK hT0 hT hc hc0 hc1 he0 he1
  exact ⟨G,hG,hprob,fun ω hw path => (hgood ω hw path).trans (add_le_add le_rfl (min_le_left _ _))⟩

end Part2.CNDHorizon.PseudoBounded
