import Part2.JointProb
noncomputable section
open Finset Real MeasureTheory
open scoped NNReal
namespace Part2.JointECND.Bank
open CNDPayment QRegret ExponentialComposition
set_option maxHeartbeats 4800000
variable {E K : Type*} [Fintype E] [Nonempty E] {b : Bank E K}
  {T : ℕ} {U : ℝ}

-- U = 4 W sqrt T. z is zero for sleeping experts and eta times the
-- centered, transported excess on each active expert.
structure Regular (b : Bank E K) (T : ℕ) (U : ℝ) : Prop where
  pos : 0 < U
  prior : b.total 0 = 1
  rate : ∀ e, 1 ≤ b.eta e * (2*U)
  spend : ∀ n ≤ T, (∑ t ∈ range n, b.charge t) ≤ 3*U/4
  step : ∀ t < T, ∃ z d : E → ℝ,
    (∀ e, b.weight (t+1) e = b.weight t e * exp (z e+d e)) ∧
    (∑ e, b.weight t e * z e) = 0 ∧ (∀ e, |z e| ≤ 1) ∧
    (∀ e, (z e)^2 ≤ 1/(T:ℝ)) ∧ (∀ e, d e ≤ b.charge t / U)

theorem total_pos (b : Bank E K) (n : ℕ) : 0 < b.total n :=
  sum_pos (fun e _ => b.positive n e) univ_nonempty

theorem log_step (h : Regular b T U) (t : ℕ) (ht : t < T) :
    b.inc t ≤ 1/(T:ℝ) + b.charge t / U := by
  obtain ⟨z,d,hw,hz,ho,hq,hd⟩ := h.step t ht
  let p := fun e => b.weight t e / b.total t
  have hpos := b.total_pos t
  have hp : ∀ e ∈ (univ : Finset E), 0 ≤ p e := fun e _ => (div_pos (b.positive _ _) hpos).le
  have hn : ∑ e, p e = 1 := by unfold p;rw [← sum_div]; exact div_self hpos.ne'
  have hc : ∑ e, p e * z e = 0 := by
    unfold p
    simp_rw [div_mul_eq_mul_div, ← sum_div,hz,zero_div]
  have hh := growth univ p z d _ _ hp hn hc (fun e _ => ho e) (fun e _ => hq e) (fun e _ => hd e)
  have hd' : b.total (t+1)/b.total t ≤ exp (1/(T:ℝ)+b.charge t/U) := by
    unfold p at hh
    simp_rw [div_mul_eq_mul_div, ← hw, ← sum_div] at hh
    exact hh
  have step := log_le_log (div_pos (b.total_pos (t+1)) hpos) hd'
  rwa [log_div (b.total_pos _).ne' hpos.ne',log_exp] at step

theorem total_le (h : Regular b T U) (n : ℕ) (hn : n ≤ T) :
    log (b.total n) ≤ 2 := by
  have hs := sum_le_sum (s:=range n) (fun t ht => log_step h t ((mem_range.mp ht).trans_le hn))
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul,← sum_div] at hs
  have ht := b.mass_end 0 n
  simp only [Nat.zero_add,h.prior,log_one,sub_zero] at ht
  rw [ht] at hs
  have hb : (∑ t ∈ range n, b.charge t) / U ≤ 3/4 := by
    rw [div_le_iff₀ h.pos]
    linarith [h.spend _ hn]
  by_cases hT : T=0
  · have he : n = 0 := by omega
    rw [he,h.prior,log_one];norm_num
  have hc : (n:ℝ)*(1/T) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hT : (0:ℝ)<T),one_mul]
    exact_mod_cast hn
  linarith

def penalty (b : Bank E K) (t : ℕ) := b.charge t + max (-b.common t) 0
def cost (E : Type*) [Fintype E] (U : ℝ) := (2*U)*(log (Fintype.card E : ℝ)+2)

inductive Fresh (b : Bank E K) (k : K) : ℕ → ℕ → ℕ → Prop
  | single (u n : ℕ) (e : E) (ha : b.arm e = k)
      (h : ∀ i < n, b.active (u+i) e)
      (hw : b.weight u e = 1/(Fintype.card E : ℝ)) : Fresh b k u n 1
  | merge {u n m c d : ℕ} : Fresh b k u n c → Fresh b k (u+n) m d →
      Fresh b k u (n+m) (c+d)

theorem piece_bound (h : Regular b T U) (u n : ℕ) (hn : u+n ≤ T)
    (e : E) (hw : b.weight u e = 1/(Fintype.card E : ℝ)) :
    b.piece u n e ≤ cost E U + ∑ i ∈ range n, b.penalty (u+i) := by
  unfold piece cost
  rw [b.mass_end,hw,one_div,log_inv]
  apply add_le_add
  · rw [div_le_iff₀ (b.pos _)]
    have hcard : 1 ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α:=E)
    have hh := mul_le_mul_of_nonneg_left (h.rate e)
      (show 0 ≤ log (Fintype.card E:ℝ)+2 by linarith [log_nonneg hcard])
    nlinarith [total_le h _ hn]
  · apply sum_le_sum
    intro i _
    unfold penalty
    rw [sub_eq_add_neg]
    exact add_le_add le_rfl (le_max_left _ _)

theorem fresh_bound (h : Regular b T U) {u n c : ℕ} {k : K}
    (f : b.Fresh k u n c) (ht : u+n ≤ T) :
    ∃ A, b.Cover k u n A ∧ A ≤ (c:ℝ) * cost E U + ∑ i ∈ range n, b.penalty (u+i) := by
  induction f with
  | single u n e ha hx hw =>
    exact ⟨_,Cover.single u n e ha hx, by simpa using piece_bound h u n ht e hw⟩
  | @merge u n m c d _ _ h₁ h₂ =>
    obtain ⟨A,ha,hA⟩ := h₁ (by omega)
    obtain ⟨B,hb,hB⟩ := h₂ (by omega)
    refine ⟨A+B,Cover.merge ha hb,?_⟩
    rw [sum_range_add,Nat.cast_add,add_mul]
    simp only [← Nat.add_assoc]
    linarith

def Covered (b : Bank E K) (T N : ℕ) :=
  ∀ k u n, u+n ≤ T → 0<n → ∃ c ≤ N, b.Fresh k u n c

theorem envelope_le (h : Regular b T U) {N : ℕ} (hc : b.Covered T N)
    (k : K) (u n : ℕ) (ht : u+n ≤ T) (hn : 0<n) :
    b.envelope k u n ≤ (N:ℝ)*cost E U + ∑ i ∈ range n, b.penalty (u+i) := by
  obtain ⟨c,hc',hf⟩ := hc k u n ht hn
  obtain ⟨A,ha,hA⟩ := fresh_bound h hf ht
  have lo : BddBelow {C | b.Cover k u n C} := by
    refine ⟨∑ i ∈ range n, b.adjusted (u+i) k, ?_⟩
    intro C hh
    change b.Cover k u n C at hh
    clear ht hn ha hA hf
    induction hh with
    | single u n e hk he => rw [← hk];exact b.segmentA3 _ _ _ he
    | @merge u n m A B _ _ h₁ h₂ =>
      rw [sum_range_add];simp only [← Nat.add_assoc];exact add_le_add h₁ h₂
  have hpos : 0 ≤ cost E U := by
    have hcard : 1 ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α:=E)
    have hp := h.pos
    have hlog := log_nonneg hcard
    unfold cost;positivity
  exact le_trans (csInf_le lo ha) (le_trans hA (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hpos) le_rfl))

variable [DecidableEq K]
def expertBudget (b : Bank E K) (T N : ℕ) (U : ℝ) (path : ℕ → K) :=
  ((switchCount T path + 1 : ℕ):ℝ) * N * cost E U + 3*U/4 +
    ∑ t ∈ range T, max (-b.common t) 0

variable [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
theorem expert_path (h : Regular b T U) {N : ℕ} (hc : b.Covered T N)
    (hT : 0 < T) (path : ℕ → K) :
    envPath b.envelope T path ≤ b.expertBudget T N U path := by
  let P := SwitchingRuns.partition path T
  have localBound (j : ℕ) (hj : j ∈ P.labels) :
      b.envelope (SwitchingRuns.label path T j) (runStart path T j) (runLength path T j) ≤
        N*cost E U + ∑ t ∈ P.block j, b.penalty t := by
    obtain ⟨hblock, hu, hn⟩ := maximal_run_geometry path T j hj
    change P.block j = _ at hblock
    rw [hblock,sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact envelope_le h hc _ _ _ hu hn
  have hs := sum_le_sum localBound
  rw [sum_add_distrib,P.sum_blocks,sum_const,nsmul_eq_mul,
      show P.labels.card = _ from maximal_run_card path T hT] at hs
  unfold penalty at hs
  rw [sum_add_distrib] at hs
  unfold expertBudget
  exact hs.trans (by linarith [h.spend T le_rfl])
/-- For A5 take noise = action residual + quantization, payment = 2(rp)_A + 2ε.
    For E4 take noise = pseudo quantization, payment = Γ + ε.
    No probabilistic independence is used in this deterministic reduction. -/
theorem path_rate (h : Regular b T U) {N : ℕ} (hc : b.Covered T N)
    (hT : 0<T) (loss : ℕ → K → ℝ) (noise : K → ℕ → ℝ) (pay : ℕ → ℝ)
    {A B : ℝ} (ha : 0 ≤ A)
    (hs : ∀ t<T, ∀ k, loss t k ≤ b.adjusted t k + noise k t + pay t)
    (hn : Tail T noise A) (hp : ∑ t ∈ range T, pay t ≤ B) (path : ℕ → K) :
    ∑ t ∈ range T, loss t (path t) ≤ b.expertBudget T N U path + A*track T path + B := by
  exact (tracking hT loss b.adjusted noise pay b.envelope _ ha hs
    (fun k u n _ _ => b.bound k u n) hn path).trans
    (add_le_add (add_le_add (expert_path h hc hT path) le_rfl) hp)

end Part2.JointECND.Bank
