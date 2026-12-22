import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix Q. One-step coordination and response
All probabilities are finite expectations at a fixed pre-action history.
-/

noncomputable section

namespace Part2.QCoordination

open Finset

section TwoUsers

variable {K : ℕ}

def weight (a b : ℝ) (i j k : Fin K) : ℝ :=
  (if k = i then b else 1) * (if k = j then a else 1)

def q (a b : ℝ) (i j k : Fin K) : ℝ :=
  weight a b i j k / ∑ l, weight a b i j l

/-- Cancellation of the common prior and the server-independent part of the loss. -/
theorem normalized_exponential (η d γ base prior : ℝ) (hp : 0 < prior)
    (i j k : Fin K) :
    let w := fun l : Fin K => prior * Real.exp (-η *
      (base + d * (if l = j then 1 else 0) - γ * ((if l = i then 1 else 0) - 1 / K)))
    w k / (∑ l, w l) = q (Real.exp (-η * d)) (Real.exp (η * γ)) i j k := by
  let c := prior * Real.exp (-η * (base + γ / K))
  have hc : 0 < c := mul_pos hp (Real.exp_pos _)
  intro w
  have hw (l : Fin K) :
      w l = c * weight (Real.exp (-η * d)) (Real.exp (η * γ)) i j l := by
    unfold w c weight
    split_ifs <;> simp only [mul_one, one_mul, mul_assoc, ← Real.exp_add] <;> congr 2 <;> ring
  simp_rw [hw]
  rw [← mul_sum, mul_div_mul_left _ _ hc.ne']
  rfl

private theorem sum_one_pin (f : Fin K → ℝ) (i : Fin K) (x y : ℝ)
    (hi : f i = x) (ho : ∀ k, k ≠ i → f k = y) :
    (∑ k, f k) = x + (K - 1 : ℝ) * y := by
  have h (k : Fin K) : f k = y + (if k = i then x - y else 0) := by
    by_cases e : k = i
    · subst k
      simp [hi]
    · simp [e, ho k e]
  simp_rw [h]
  simp [sum_add_distrib]
  ring

private theorem sum_two_pins (f : Fin K → ℝ) (i j : Fin K) (hij : i ≠ j)
    (x y : ℝ) (hi : f i = x) (hj : f j = y)
    (ho : ∀ k, k ≠ i → k ≠ j → f k = 1) :
    (∑ k, f k) = x + y + K - 2 := by
  have h (k : Fin K) : f k = 1 + (if k = i then x - 1 else 0) +
      (if k = j then y - 1 else 0) := by
    by_cases e : k = i
    · subst k
      simp [hi, hij]
    by_cases d : k = j
    · subst k
      simp [hj, e]
    simp [e, d, ho k e d]
  simp_rw [h]
  simp [sum_add_distrib]
  ring

def Ps (N a b : ℝ) := (a ^ 2 * b ^ 2 + N - 1) / (a * b + N - 1) ^ 2
def Pd (N a b : ℝ) := (2 * a * b + N - 2) / (a + b + N - 2) ^ 2
def mix (N a b : ℝ) := (Ps N a b + (N - 1) * Pd N a b) / N

def collision (a b : ℝ) (i j : Fin K) :=
  ∑ k, q a b i j k * q a b j i k

theorem collision_same (a b : ℝ) (i : Fin K) : collision a b i i = Ps K a b := by
  have hw : (∑ k, weight a b i i k) = a * b + (K - 1 : ℝ) * 1 :=
    sum_one_pin _ i _ _ (by simp [weight, mul_comm]) (by intro k h; simp [weight, h])
  have hprod : (∑ k, weight a b i i k * weight a b i i k) =
      a ^ 2 * b ^ 2 + (K - 1 : ℝ) * 1 :=
    sum_one_pin _ i _ _ (by simp [weight]; ring) (by intro k h; simp [weight, h])
  unfold collision q Ps
  simp_rw [div_mul_div_comm]
  rw [← sum_div, hprod, hw, ← sq]
  ring

theorem collision_diff (a b : ℝ) (i j : Fin K) (hij : i ≠ j) :
    collision a b i j = Pd K a b := by
  have hw {r s : Fin K} (hrs : r ≠ s) :
      (∑ k, weight a b r s k) = b + a + K - 2 :=
    sum_two_pins _ r s hrs _ _ (by simp [weight, hrs]) (by simp [weight, hrs.symm])
      (by intro k h g; simp [weight, h, g])
  have hprod : (∑ k, weight a b i j k * weight a b j i k) =
      b * a + a * b + K - 2 :=
    sum_two_pins _ i j hij _ _ (by simp [weight, hij]) (by simp [weight, hij.symm])
      (by intro k h g; simp [weight, h, g])
  unfold collision q Pd
  simp_rw [div_mul_div_comm]
  rw [← sum_div, hprod, hw hij, hw hij.symm, ← sq]
  ring

def actual (K : ℕ) (a b : ℝ) :=
  (∑ i : Fin K, ∑ j, collision a b i j) / (K : ℝ) ^ 2

theorem actual_eq (K : ℕ) (a b : ℝ) : actual K a b = mix K a b := by
  have h (i : Fin K) : (∑ j, collision a b i j) = Ps K a b + (K - 1 : ℝ) * Pd K a b :=
    sum_one_pin _ i _ _ (collision_same a b i) (fun j hj => collision_diff a b i j hj.symm)
  unfold actual mix
  simp_rw [h]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases e : (K : ℝ) = 0
  · simp [e]
  field_simp

theorem q_mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : Fin K) :
    ∑ k, q a b i j k = 1 := by
  have hw (l : Fin K) : 0 < weight a b i j l := by
    unfold weight
    split_ifs <;> positivity
  have h : 0 < ∑ l, weight a b i j l :=
    sum_pos (fun k _ => hw k) ⟨i, mem_univ i⟩
  unfold q
  rw [← sum_div, div_self h.ne']

theorem q_equivariant (a b : ℝ) (e : Equiv.Perm (Fin K)) (i j k : Fin K) :
    q a b (e i) (e j) (e k) = q a b i j k := by
  unfold q
  rw [← Equiv.sum_comp e (weight a b (e i) (e j))]
  simp [weight]

/-- Sum over an independent uniform own action and opponent action, before division by K². -/
theorem q_sum_inputs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : Fin K) :
    (∑ i, ∑ j, q a b i j k) = K := by
  have hm (l : Fin K) : (∑ i, ∑ j, q a b i j l) = ∑ i, ∑ j, q a b i j k := by
    let e := Equiv.swap k l
    rw [← Equiv.sum_comp e (fun i => ∑ j, q a b i j l)]
    apply sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e (fun j => q a b (e i) j l)]
    apply sum_congr rfl
    intro j _
    simpa only [show e k = l from Equiv.swap_apply_left k l] using q_equivariant a b e i j k
  have h : (K : ℝ) * (∑ i, ∑ j, q a b i j k) = (K : ℝ) * K := by
    calc
      _ = ∑ l : Fin K, ∑ i, ∑ j, q a b i j l := by simp_rw [hm]; simp
      _ = ∑ i, ∑ j, ∑ l, q a b i j l := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp [q_mass ha hb]
  have hk : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  exact mul_left_cancel₀ hk.ne' h

/-- Four independent uniform inputs, grouped as (shadow i, j) and (shadow j, i). -/
def shadow (K : ℕ) (a b : ℝ) :=
  (∑ k : Fin K, ∑ i', ∑ j, ∑ j', ∑ i, q a b i' j k * q a b j' i k) / (K : ℝ) ^ 4

theorem shadow_eq (K : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    shadow K a b = 1 / K := by
  unfold shadow
  simp_rw [← mul_sum, ← sum_mul, q_sum_inputs ha hb]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases e : (K : ℝ) = 0
  · simp [e]
  field_simp

theorem uncorrected_eq (K : ℕ) (hK : 2 ≤ (K : ℝ)) {a : ℝ} (ha : 0 < a) :
    actual K a 1 = 1 / K := by
  have h : 0 < a + (K : ℝ) - 1 := by linarith
  have hk : 0 < (K : ℝ) := by linarith
  rw [actual_eq]
  unfold mix Ps Pd
  rw [mul_one, show a + 1 + K - 2 = a + (K : ℝ) - 1 by ring]
  field_simp
  ring

theorem mix_lt {N a b : ℝ} (hN : 2 ≤ N) (ha : 0 < a) (ha' : a < 1) (hb : 1 < b) :
    mix N a b < 1 / N := by
  have hn : 0 < N := by linarith
  have hb' : 0 < b := by linarith
  have hs : 0 < a * b + N - 1 := by linarith [mul_pos ha hb']
  have hd : 0 < a + b + N - 2 := by linarith
  have hu : 0 < b + N - 1 := by linarith
  have hl : 0 < a + N - 1 := by linarith
  have hbound : |(a*b-1)/(a*b+N-1)| < (b-a)/(a+b+N-2) := by
    rw [abs_lt, neg_lt]
    constructor
    · rw [← neg_div, neg_sub]
      apply lt_trans (b := (1-a)/(a+N-1))
      · rw [div_lt_div_iff₀ hs hl]
        linarith only [mul_pos hn (mul_pos ha (sub_pos.mpr hb))]
      · rw [div_lt_div_iff₀ hl hd]
        linarith only [mul_pos (sub_pos.mpr hb) (show 0 < 2*a+N-2 by linarith)]
    · apply lt_trans (b := (b-1)/(b+N-1))
      · rw [div_lt_div_iff₀ hs hu]
        linarith only [mul_pos hn (mul_pos hb' (sub_pos.mpr ha'))]
      · rw [div_lt_div_iff₀ hu hd]
        linarith only [mul_pos (sub_pos.mpr ha') (show 0 < 2*b+N-2 by linarith)]
  have hdpos : 0 < (b-a)/(a+b+N-2) := div_pos (by linarith) hd
  have hsq := sq_lt_sq.mpr (hbound.trans_eq (abs_of_pos hdpos).symm)
  rw [div_pow, div_pow] at hsq
  have he : 0 ≤ 2*(N-2)*(1-a)*(b-1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
  have hdiff := hsq.trans_le (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right he) (sq_nonneg _))
  have hps : Ps N a b - 1/N = (N-1)/N * ((a*b-1)^2/(a*b+N-1)^2) := by
    unfold Ps
    field_simp
    ring
  have hpd : Pd N a b - 1/N = -(1/N) *
      (((b-a)^2 + 2*(N-2)*(1-a)*(b-1))/(a+b+N-2)^2) := by
    unfold Pd
    field_simp
    ring
  unfold mix
  apply (div_lt_div_iff_of_pos_right hn).mpr
  have heq : N * (1/N) = 1 := by field_simp
  have ht := mul_lt_mul_of_pos_left hdiff (show 0 < (N-1)/N from div_pos (by linarith) hn)
  simp only [div_eq_mul_inv] at hps hpd heq ht
  linarith only [heq, hps, congrArg (fun z => (N-1)*z) hpd, ht]

theorem unilateral_minimum (hK : 2 ≤ K) (j : Fin K) {d : ℝ} (hd : 0 < d) (base : ℝ) :
    IsLeast (Set.range fun k : Fin K => base + d * (if k = j then (1 : ℝ) else 0)) base := by
  constructor
  · let z : Fin K := ⟨0, by omega⟩
    let o : Fin K := ⟨1, by omega⟩
    have hz : z ≠ o := by simp [z, o]
    by_cases hj : z = j
    · exact ⟨o, by simp [show o ≠ j by rw [← hj]; exact hz.symm]⟩
    · exact ⟨z, by simp [hj]⟩
  · rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs <;> linarith

/-- If collision has probability P, the excess over the unilateral minimum is dP.
The mean delay uses the same calculation with the mean of the two private costs. -/
theorem expected_collision_cost (base d P : ℝ) :
    P * (base + d) + (1 - P) * base = base + d * P ∧
    P * ((base + d) - base) + (1 - P) * (base - base) = d * P := by
  constructor <;> ring

theorem proposition_Q1 (K : ℕ) (hK : 2 ≤ K) {η d γ : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hγ : 0 < γ) (c ψ₁ ψ₂ : ℝ) :
    let a := Real.exp (-η*d)
    let b := Real.exp (η*γ)
    let P := actual K a b
    let base := c + (ψ₁ + ψ₂)/2
    ∀ control : ℝ, control = actual K a 1 ∨ control = shadow K a b →
      control = 1 / K ∧ P < control ∧ d*P < d*control ∧
        base + d*P < base + d*control ∧ 0 < d*(control-P) := by
  intro a b P base control hc
  have hk : 2 ≤ (K : ℝ) := by exact_mod_cast hK
  have ha : 0 < a := Real.exp_pos _
  have ha' : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (mul_pos hη hγ)
  have e : control = 1 / K := by
    rcases hc with h | h
    · exact h.trans (uncorrected_eq _ hk ha)
    · exact h.trans (shadow_eq _ ha (by linarith : 0 < b))
  have h : P < control := by
    unfold P
    rw [e, actual_eq]
    exact mix_lt hk ha ha' hb
  have ht := mul_lt_mul_of_pos_left h hd
  exact ⟨e, h, ht, add_lt_add_left ht _, mul_pos hd (sub_pos.mpr h)⟩

end TwoUsers

section OptimalStrength

open Filter Topology

/-- Extend the probability to the compact interval in x = 1/b.
At x = 0 this represents an infinitely strong action correction. -/
def scaledSame (N a x : ℝ) :=
  (a^2 + (N-1)*x^2) / (a + (N-1)*x)^2

def scaledDiff (N a x : ℝ) :=
  (2*a*x + (N-2)*x^2) / (1 + (a+N-2)*x)^2

def scaled (N a x : ℝ) :=
  (scaledSame N a x + (N-1)*scaledDiff N a x) / N

theorem scaled_at_inv (N a b : ℝ) (hb : 0 < b) :
    scaledSame N a b⁻¹ = Ps N a b ∧ scaledDiff N a b⁻¹ = Pd N a b := by
  have hs : a + (N-1)*b⁻¹ = (a*b+N-1)*b⁻¹ := by field_simp; ring
  have hd : 1 + (a+N-2)*b⁻¹ = (a+b+N-2)*b⁻¹ := by field_simp; ring
  have hs' : a^2 + (N-1)*(b⁻¹)^2 = (a^2*b^2+N-1)*(b⁻¹)^2 := by field_simp; ring
  have hd' : 2*a*b⁻¹ + (N-2)*(b⁻¹)^2 = (2*a*b+N-2)*(b⁻¹)^2 := by field_simp; ring
  have hn : (b⁻¹)^2 ≠ 0 := by positivity
  unfold scaledSame scaledDiff Ps Pd
  rw [hs, hd, hs', hd', mul_pow _ b⁻¹, mul_pow _ b⁻¹,
    mul_div_mul_right _ _ hn, mul_div_mul_right _ _ hn]
  exact ⟨rfl, rfl⟩

theorem scaled_actual (K : ℕ) (a b : ℝ) (hb : 0 < b) :
    scaled K a b⁻¹ = actual K a b := by
  rw [actual_eq]
  unfold scaled mix
  rw [(scaled_at_inv K a b hb).1, (scaled_at_inv K a b hb).2]

theorem scaled_zero (N a : ℝ) (ha : 0 < a) : scaled N a 0 = 1/N := by
  simp [scaled, scaledSame, scaledDiff, ha.ne']

theorem scaled_continuous {N a x : ℝ} (hN : 2 ≤ N) (ha : 0 < a) (hx : 0 ≤ x) :
    ContinuousAt (scaled N a) x := by
  have hN' : 0 < N := by linarith
  have hs : 0 < a + (N-1)*x :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg (by linarith) hx)
  have hd : 0 < 1 + (a+N-2)*x :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) hx)
  unfold scaled scaledSame scaledDiff
  fun_prop (disch := positivity)

theorem actual_limit_atTop (K : ℕ) (hK : 2 ≤ K) {a : ℝ} (ha : 0 < a) :
    Tendsto (actual K a) atTop (𝓝 (1/(K : ℝ))) := by
  have hc := scaled_continuous (N := (K : ℝ)) (by exact_mod_cast hK) ha (le_refl 0)
  have ht := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [scaled_zero _ _ ha] at ht
  exact ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun b hb => scaled_actual K a b hb)

theorem actual_limit_one (K : ℕ) (hK : 2 ≤ K) {a : ℝ} (ha : 0 < a) :
    Tendsto (actual K a) (𝓝 1) (𝓝 (1/(K : ℝ))) := by
  have hk : 2 ≤ (K : ℝ) := by exact_mod_cast hK
  have hc := scaled_continuous hk ha zero_le_one
  have hi : Tendsto (fun b : ℝ => b⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 (1 : ℝ))).inv₀ one_ne_zero
  have ht := hc.tendsto.comp hi
  have h1 := scaled_actual K a 1 one_pos
  rw [inv_one, uncorrected_eq K hk ha] at h1
  rw [h1] at ht
  exact ht.congr' ((lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono
    fun b hb => scaled_actual K a b hb)

theorem finite_optimal_strength (K : ℕ) (hK : 2 ≤ K) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ b : ℝ, 1 < b ∧ actual K a b < 1/K ∧
      ∀ t : ℝ, 1 ≤ t → actual K a b ≤ actual K a t := by
  have hk : 2 ≤ (K : ℝ) := by exact_mod_cast hK
  have hc : ContinuousOn (scaled K a) (Set.Icc 0 1) :=
    fun _ hx => (scaled_continuous hk ha hx.1).continuousWithinAt
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hc
  have hstrict : scaled K a x < 1/K := by
    apply lt_of_le_of_lt (hmin (show (2:ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num))
    rw [scaled_actual K a 2 (by norm_num), actual_eq]
    exact mix_lt hk ha ha' (by norm_num)
  have hx0 : 0 < x := hx.1.lt_of_ne (by
    intro e
    rw [← e, scaled_zero _ _ ha] at hstrict
    exact lt_irrefl _ hstrict)
  have hx1 : x < 1 := hx.2.lt_of_ne (by
    intro e
    have h1 := scaled_actual K a 1 one_pos
    rw [inv_one, uncorrected_eq K hk ha] at h1
    rw [e, h1] at hstrict
    exact lt_irrefl _ hstrict)
  refine ⟨x⁻¹, ?_, ?_, ?_⟩
  · rw [← one_div, lt_div_iff₀ hx0, one_mul]
    exact hx1
  · rw [← scaled_actual K a _ (inv_pos.mpr hx0), inv_inv]
    exact hstrict
  · intro t ht
    have ht' : 0 < t := by linarith
    rw [← scaled_actual K a _ (inv_pos.mpr hx0), inv_inv, ← scaled_actual K a t ht']
    apply hmin
    exact ⟨(inv_pos.mpr ht').le, by rw [← one_div, div_le_iff₀ ht', one_mul]; exact ht⟩

theorem finite_optimal_gamma (K : ℕ) (hK : 2 ≤ K) {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    let a := Real.exp (-η*d)
    ∃ γ : ℝ, 0 < γ ∧ actual K a (Real.exp (η*γ)) < 1/K ∧
      ∀ t : ℝ, 0 ≤ t → actual K a (Real.exp (η*γ)) ≤ actual K a (Real.exp (η*t)) := by
  intro a
  have ha : 0 < a := Real.exp_pos _
  have ha' : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  obtain ⟨b, hb, hstrict, hmin⟩ := finite_optimal_strength K hK ha ha'
  refine ⟨Real.log b / η, div_pos (Real.log_pos hb) hη, ?_⟩
  rw [show η * (Real.log b / η) = Real.log b by field_simp, Real.exp_log (by linarith : 0 < b)]
  exact ⟨hstrict, fun t ht => hmin _ (Real.one_le_exp_iff.mpr (mul_nonneg hη.le ht))⟩


theorem conditional_limits_atTop (N a : ℝ) (ha : 0 < a) :
    Tendsto (Ps N a) atTop (𝓝 1) ∧ Tendsto (Pd N a) atTop (𝓝 0) := by
  have hs : ContinuousAt (scaledSame N a) 0 := by
    unfold scaledSame
    fun_prop (disch := simp [ha.ne'])
  have hd : ContinuousAt (scaledDiff N a) 0 := by
    unfold scaledDiff
    fun_prop (disch := simp)
  have hs0 : scaledSame N a 0 = 1 := by simp [scaledSame, ha.ne']
  have hd0 : scaledDiff N a 0 = 0 := by simp [scaledDiff]
  have hs' := hs.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hd' := hd.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [hs0] at hs'
  rw [hd0] at hd'
  exact ⟨hs'.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun b hb => (scaled_at_inv N a b hb).1),
    hd'.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun b hb => (scaled_at_inv N a b hb).2)⟩

theorem four_server_example :
    Ps 4 (1/2) 2 = 1/4 ∧ Pd 4 (1/2) 2 = 16/81 ∧
    actual 4 (1/2) 2 = 91/432 ∧ 1/4 - actual 4 (1/2) 2 = 17/432 := by
  rw [actual_eq]
  norm_num [mix, Ps, Pd]

end OptimalStrength

section TwoServers

open Function

variable {U : Type*} [Fintype U] [DecidableEq U]

def coin (p : ℝ) (v : Bool) := if v then p else 1-p

def law (p : U → ℝ) (x : U → Bool) := ∏ i, coin (p i) (x i)

def avg (p : U → ℝ) (f : (U → Bool) → ℝ) := ∑ x, law p x * f x

def resample (p : U → ℝ) (i : U) (f : (U → Bool) → ℝ) (x : U → Bool) :=
  p i * f (update x i true) + (1 - p i) * f (update x i false)

theorem law_mass (p : U → ℝ) : ∑ x, law p x = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i v => coin (p i) v)]
  simp [coin]

theorem avg_mono {p : U → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {f g : (U → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left (h x)
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

private def exchange (i : U) : Equiv.Perm ((U → Bool) × Bool) where
  toFun z := (update z.1 i z.2, z.1 i)
  invFun z := (update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

private theorem exchange_mass (p : U → ℝ) (x : U → Bool) (i : U) (v : Bool) :
    law p (update x i v) * coin (p i) (x i) = law p x * coin (p i) v := by
  have h : (∏ j ∈ univ.erase i, coin (p j) (update x i v j)) =
      ∏ j ∈ univ.erase i, coin (p j) (x j) := by
    apply prod_congr rfl
    intro j hj
    simp [update_of_ne (mem_erase.mp hj).1]
  unfold law
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => coin (p j) (x j)) (mem_univ i), h, update_self]
  ring

/-- Swapping an action with its independent shadow preserves the joint product law. -/
theorem avg_resample (p : U → ℝ) (i : U) (f : (U → Bool) → ℝ) :
    avg p (resample p i f) = avg p f := by
  let g := fun z : (U → Bool) × Bool => law p z.1 * coin (p i) z.2 * f z.1
  have h := Equiv.sum_comp (exchange i) g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change (∑ x, ∑ v, law p (update x i v) * coin (p i) (x i) * f (update x i v)) =
    ∑ x, ∑ v, law p x * coin (p i) v * f x at h
  simp_rw [exchange_mass, Fintype.sum_bool, coin, if_true, Bool.false_eq_true, if_false] at h
  unfold avg resample
  convert h using 1 <;> apply sum_congr rfl <;> intro x _ <;> ring

def Rising (i : U) (f : (U → Bool) → ℝ) :=
  ∀ x, f (update x i false) ≤ f (update x i true)

def Falling (i : U) (f : (U → Bool) → ℝ) :=
  ∀ x, f (update x i true) ≤ f (update x i false)

theorem bernoulli_covariance (p f₀ f₁ g₀ g₁ : ℝ) :
    p * (f₁*g₁) + (1-p) * (f₀*g₀) -
    (p*f₁ + (1-p)*f₀) * (p*g₁ + (1-p)*g₀) =
    p*(1-p)*(f₁-f₀)*(g₁-g₀) := by ring

theorem resample_product_le {p : U → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {i : U} {f g : (U → Bool) → ℝ} (hf : Rising i f) (hg : Falling i g) :
    avg p (fun x => f x * g x) ≤ avg p (fun x => resample p i f x * g x) := by
  rw [← avg_resample p i (fun x => f x * g x),
    ← avg_resample p i (fun x => resample p i f x * g x)]
  apply avg_mono hp
  intro x
  unfold resample
  simp only [update_idem]
  have h := bernoulli_covariance (p i) (f (update x i false)) (f (update x i true))
    (g (update x i false)) (g (update x i true))
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2))
      (sub_nonneg.mpr (hf x))) (sub_nonpos.mpr (hg x))
  linarith only [h, hn]

omit [Fintype U] in
theorem falling_resample {p : U → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {i j : U} (hij : i ≠ j) {f : (U → Bool) → ℝ} (hf : Falling j f) :
    Falling j (resample p i f) := by
  intro x
  unfold resample
  simp only [update_comm hij.symm]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf _) (hp i).1)
    (mul_le_mul_of_nonneg_left (hf _) (sub_nonneg.mpr (hp i).2))

def shadowPolicy (p : U → ℝ) (F : U → (U → Bool) → ℝ) (i : U) :=
  resample p i (F i)


/-- Integrating the entire vector of independent shadows gives a product law
for the next actions, with the shadowPolicy parameters. -/
theorem shadow_law (p : U → ℝ) (F : U → (U → Bool) → ℝ) (x z : U → Bool) :
    (∑ y : U → Bool, law p y * law (fun i => F i (update x i (y i))) z) =
    law (fun i => shadowPolicy p F i x) z := by
  unfold law
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i v =>
    coin (p i) v * coin (F i (update x i v)) (z i))]
  apply prod_congr rfl
  intro i _
  cases h : z i <;> simp [coin, shadowPolicy, resample]
  ring

theorem shadow_average (p : U → ℝ) (F : U → (U → Bool) → ℝ) (x : U → Bool)
    (f : (U → Bool) → ℝ) :
    avg p (fun y => avg (fun i => F i (update x i (y i))) f) =
    avg (fun i => shadowPolicy p F i x) f := by
  unfold avg
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_mul, shadow_law]

def joint (p : U → ℝ) (F : U → (U → Bool) → ℝ) (i j : U) :=
  avg p (fun x => F i x * F j x)

def complement (F : U → (U → Bool) → ℝ) (i : U) (x : U → Bool) := 1 - F i x

/- Integrating out two independent shadows conditional on the actual profile. -/
omit [Fintype U] in
theorem shadow_pair_factor (p : U → ℝ) (F : U → (U → Bool) → ℝ) (i j : U)
    (x : U → Bool) :
    (∑ v, ∑ w, coin (p i) v * coin (p j) w *
      (F i (update x i v) * F j (update x j w))) =
      shadowPolicy p F i x * shadowPolicy p F j x := by
  simp [coin, shadowPolicy, resample]
  ring

def MonotonePolicy (F : U → (U → Bool) → ℝ) :=
  (∀ i, Rising i (F i)) ∧ ∀ i j, i ≠ j → Falling j (F i)

theorem joint_le {p : U → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {F : U → (U → Bool) → ℝ} (hF : MonotonePolicy F) {i j : U} (hij : i ≠ j) :
    joint p F i j ≤ joint p (shadowPolicy p F) i j := by
  have h₁ := resample_product_le hp (hF.1 i) (hF.2 j i hij.symm)
  have h₂ := resample_product_le hp (hF.1 j) (falling_resample hp hij (hF.2 i j hij))
  apply h₁.trans
  unfold joint shadowPolicy
  simpa only [mul_comm] using h₂

theorem avg_complement (p : U → ℝ) (F : U → (U → Bool) → ℝ) (i : U) :
    avg p (complement F i) = 1 - avg p (F i) := by
  simp only [avg, complement, mul_sub, mul_one, sum_sub_distrib, law_mass]

theorem joint_complement (p : U → ℝ) (F : U → (U → Bool) → ℝ) (i j : U) :
    joint p (complement F) i j = 1 - avg p (F i) - avg p (F j) + joint p F i j := by
  unfold joint avg complement
  rw [← law_mass p, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [law_mass]
  ring

theorem proposition_Q2_marginal (p : U → ℝ) (F : U → (U → Bool) → ℝ) (i : U) :
    avg p (F i) = avg p (shadowPolicy p F i) ∧
    avg p (complement F i) = avg p (complement (shadowPolicy p F) i) := by
  simp [avg_complement, shadowPolicy, avg_resample]

theorem proposition_Q2_pair {p : U → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {F : U → (U → Bool) → ℝ} (hF : MonotonePolicy F) {i j : U} (hij : i ≠ j) :
    let S := shadowPolicy p F
    joint p F i j ≤ joint p S i j ∧
    joint p (complement F) i j ≤ joint p (complement S) i j ∧
    joint p F i j + joint p (complement F) i j ≤
      joint p S i j + joint p (complement S) i j := by
  intro S
  have h₁ := joint_le hp hF hij
  have h₂ : joint p (complement F) i j ≤ joint p (complement S) i j := by
    rw [joint_complement, joint_complement, (proposition_Q2_marginal p F i).1,
      (proposition_Q2_marginal p F j).1]
    exact add_le_add le_rfl h₁
  exact ⟨h₁, h₂, add_le_add h₁ h₂⟩

def hit (v : Bool) (i : U) (x : U → Bool) : ℝ := if x i = v then 1 else 0

theorem avg_hit (p : U → ℝ) (v : Bool) (i : U) : avg p (hit v i) = coin (p i) v := by
  rw [← avg_resample p i, avg]
  cases v <;> simp [resample, hit, coin, ← sum_mul, law_mass]

theorem avg_hits (p : U → ℝ) (v : Bool) {i j : U} (hij : i ≠ j) :
    avg p (fun x => hit v i x * hit v j x) = coin (p i) v * coin (p j) v := by
  rw [← avg_resample p i, ← avg_hit p v j]
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  cases v <;> simp [resample, hit, coin, update_of_ne hij.symm] <;> ring_nf

/-- Realized public load cost plus private costs at a single server. -/
def totalAt (v : Bool) (c d : ℝ) (ψ : U → ℝ) (x : U → Bool) :=
  let L := ∑ i, hit v i x
  L * (c + d*L) + ∑ i, ψ i * hit v i x

theorem totalAt_expansion (v : Bool) (c d : ℝ) (ψ : U → ℝ) (x : U → Bool) :
    totalAt v c d ψ x = ∑ i, ((c+d+ψ i)*hit v i x +
      d * ∑ j ∈ univ.erase i, hit v i x * hit v j x) := by
  have h (i : U) : (∑ j ∈ univ.erase i, hit v i x * hit v j x) =
      hit v i x * (∑ j, hit v j x) - hit v i x := by
    rw [← mul_sum, ← sum_erase_add univ (fun j => hit v j x) (mem_univ i)]
    unfold hit
    split_ifs <;> ring
  simp_rw [h]
  unfold totalAt
  simp only [add_mul, mul_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

private theorem avg_sum (p : U → ℝ) (s : Finset U) (g : U → (U → Bool) → ℝ) :
    avg p (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg p (g i) := by
  simp only [avg, mul_sum]
  exact sum_comm

private theorem avg_scale (p : U → ℝ) (a : ℝ) (f : (U → Bool) → ℝ) :
    avg p (fun x => a * f x) = a * avg p f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

private theorem avg_add (p : U → ℝ) (f g : (U → Bool) → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp [avg, mul_add, sum_add_distrib]

theorem avg_totalAt (r : U → ℝ) (v : Bool) (c d : ℝ) (ψ : U → ℝ) :
    avg r (totalAt v c d ψ) =
      ∑ i, ((c+d+ψ i)*coin (r i) v + d * ∑ j ∈ univ.erase i, coin (r i) v * coin (r j) v) := by
  rw [show totalAt v c d ψ = _ from funext (totalAt_expansion v c d ψ), avg_sum]
  apply sum_congr rfl
  intro i _
  rw [avg_add, avg_scale, avg_hit, avg_scale, avg_sum]
  congr 2
  apply sum_congr rfl
  intro j hj
  exact avg_hits r v (mem_erase.mp hj).1.symm

def serverPolicy (v : Bool) (F : U → (U → Bool) → ℝ) (i : U) (x : U → Bool) :=
  coin (F i x) v

def expectedAt (p : U → ℝ) (F : U → (U → Bool) → ℝ)
    (v : Bool) (c d : ℝ) (ψ : U → ℝ) :=
  avg p (fun x => avg (fun i => F i x) (totalAt v c d ψ))

theorem expectedAt_eq (p : U → ℝ) (F : U → (U → Bool) → ℝ)
    (v : Bool) (c d : ℝ) (ψ : U → ℝ) :
    let G := serverPolicy v F
    expectedAt p F v c d ψ =
      ∑ i, ((c+d+ψ i)*avg p (G i) + d * ∑ j ∈ univ.erase i, joint p G i j) := by
  intro G
  unfold expectedAt
  simp_rw [avg_totalAt]
  rw [avg_sum]
  apply sum_congr rfl
  intro i _
  rw [avg_add, avg_scale, avg_scale, avg_sum]
  rfl

theorem expectedAt_le {p : U → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {F : U → (U → Bool) → ℝ} (hF : MonotonePolicy F)
    (v : Bool) (c : ℝ) {d : ℝ} (hd : 0 ≤ d) (ψ : U → ℝ) :
    expectedAt p F v c d ψ ≤ expectedAt p (shadowPolicy p F) v c d ψ := by
  rw [expectedAt_eq, expectedAt_eq]
  apply sum_le_sum
  intro i _
  have hm : avg p (serverPolicy v F i) = avg p (serverPolicy v (shadowPolicy p F) i) := by
    cases v
    · exact (proposition_Q2_marginal p F i).2
    · exact (proposition_Q2_marginal p F i).1
  rw [hm]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hd
  apply sum_le_sum
  intro j hj
  have h := proposition_Q2_pair hp hF (mem_erase.mp hj).1.symm
  cases v
  · exact h.2.1
  · exact h.1

def meanDelay (p : U → ℝ) (F : U → (U → Bool) → ℝ)
    (c d : Bool → ℝ) (ψ : Bool → U → ℝ) :=
  (∑ v, expectedAt p F v (c v) (d v) (ψ v)) / Fintype.card U

theorem proposition_Q2_delay {p : U → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {F : U → (U → Bool) → ℝ} (hF : MonotonePolicy F)
    (c d : Bool → ℝ) (hd : ∀ v, 0 ≤ d v) (ψ : Bool → U → ℝ) :
    meanDelay p F c d ψ ≤ meanDelay p (shadowPolicy p F) c d ψ := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun v _ => expectedAt_le hp hF v (c v) (hd v) (ψ v)


/-- Number of other users at server one. -/
def others (i : U) (x : U → Bool) : ℕ :=
  ∑ j ∈ univ.erase i, if x j then 1 else 0

theorem others_self (i : U) (x : U → Bool) (v : Bool) :
    others i (update x i v) = others i x := by
  apply sum_congr rfl
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

theorem others_mono (i j : U) (x : U → Bool) :
    others i (update x j false) ≤ others i (update x j true) := by
  apply sum_le_sum
  intro k _
  by_cases e : k = j
  · subst k
    simp
  · rw [update_of_ne e, update_of_ne e]

def logistic (η r z : ℝ) := 1 / (1 + r * Real.exp (η * z))

theorem logistic_anti {η r z z' : ℝ} (hη : 0 < η) (hr : 0 < r) (hz : z ≤ z') :
    logistic η r z' ≤ logistic η r z := by
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hη.le)) hr.le)

/-- r is the positive ratio of prior weights, ψ the predicted private cost difference. -/
def exponentialPolicy (p η γ r ψ : U → ℝ) (C₁ C₂ : ℕ → ℝ) (i : U) (x : U → Bool) :=
  logistic (η i) (r i) (C₁ (others i x + 1) - C₂ (Fintype.card U - others i x) +
    ψ i - 2 * γ i * ((if x i then 1 else 0) - p i))

theorem exponentialPolicy_monotone (p η γ r ψ : U → ℝ) (C₁ C₂ : ℕ → ℝ)
    (hη : ∀ i, 0 < η i) (hγ : ∀ i, 0 ≤ γ i) (hr : ∀ i, 0 < r i)
    (h₁ : Monotone C₁) (h₂ : Monotone C₂) :
    MonotonePolicy (exponentialPolicy p η γ r ψ C₁ C₂) := by
  constructor
  · intro i x
    unfold exponentialPolicy
    apply logistic_anti (hη i) (hr i)
    simp only [others_self, update_self, Bool.false_eq_true, if_true, if_false]
    linarith only [hγ i]
  · intro i j hij x
    unfold exponentialPolicy
    apply logistic_anti (hη i) (hr i)
    rw [update_of_ne hij, update_of_ne hij]
    have hm := others_mono i j x
    exact sub_le_sub (add_le_add (sub_le_sub (h₁ (Nat.add_le_add_right hm 1))
      (h₂ (Nat.sub_le_sub_left hm _))) le_rfl) le_rfl

end TwoServers

section Response

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [Fintype Ω]

def probability (w : Ω → ℝ) (A : Ω → S) (k : S) :=
  ∑ z, if A z = k then w z else 0

def conditionalMean (w : Ω → ℝ) (A : Ω → S) (Y : Ω → S → ℝ) (k : S) :=
  (∑ z, (if A z = k then w z else 0) * Y z k) / probability w A k

def response (w : Ω → ℝ) (A : Ω → S) (Y : Ω → S → ℝ) (baseline : S → ℝ) :=
  ∑ z, w z * ∑ k, ((if A z = k then 1 else 0) - probability w A k) *
    (Y z k - baseline k)

omit [Fintype S] in
/-- A zero-probability action has no contribution, including when its
conditional mean is defined by a totalized division. -/
theorem conditionalMean_mul (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z)
    (A : Ω → S) (Y : Ω → S → ℝ) (k : S) :
    probability w A k * conditionalMean w A Y k =
      ∑ z, (if A z = k then w z else 0) * Y z k := by
  by_cases h : probability w A k = 0
  · rw [h, zero_mul]
    symm
    apply sum_eq_zero
    intro z _
    have hz : (if A z = k then w z else 0) = 0 := by
      refine le_antisymm ?_ (by split <;> simp [hw])
      conv_rhs => rw [← h]
      exact single_le_sum (f := fun t => if A t = k then w t else 0)
        (fun t _ => by dsimp only; split <;> simp [hw]) (mem_univ z)
    rw [hz, zero_mul]
  unfold conditionalMean
  field_simp

theorem response_identity (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z) (hm : ∑ z, w z = 1)
    (A : Ω → S) (Y : Ω → S → ℝ) (baseline : S → ℝ) :
    response w A Y baseline =
      ∑ k with 0 < probability w A k, probability w A k *
        (conditionalMean w A Y k - ∑ z, w z * Y z k) := by
  have hn (k : S) : 0 ≤ probability w A k :=
    sum_nonneg fun z _ => by split <;> simp [hw]
  rw [sum_filter_of_ne (by
    intro k _ h
    exact lt_of_le_of_ne (hn k) (by
      intro e
      exact h (by rw [← e, zero_mul])))]
  unfold response
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sub, conditionalMean_mul w hw]
  have hc : (∑ z, w z * (((if A z = k then 1 else 0) - probability w A k) *
      (Y z k - baseline k))) =
      (∑ z, (if A z = k then w z else 0) * Y z k) -
      probability w A k * (∑ z, w z * Y z k) -
      (probability w A k - probability w A k * (∑ z, w z)) * baseline k := by
    conv_rhs => lhs; rhs; rw [mul_sum]
    conv_rhs => rhs; lhs; rhs; rw [mul_sum]
    conv_rhs => rhs; lhs; lhs; unfold probability
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    split_ifs <;> ring
  rw [hc, hm]
  ring

theorem response_baseline_invariant (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z) (hm : ∑ z, w z = 1)
    (A : Ω → S) (Y : Ω → S → ℝ) (baseline : S → ℝ) :
    response w A Y baseline = response w A Y (fun _ => 0) := by
  rw [response_identity w hw hm, response_identity w hw hm]

end Response

end Part2.QCoordination
