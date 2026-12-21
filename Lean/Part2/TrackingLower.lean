import Part2.Pairwise
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Signs model the oblivious two-level public cost sequence. An index below N
is flipped while all earlier observations and the learner's random tape are fixed. -/
noncomputable section
namespace Part2.TrackingLower
open Finset
open scoped BigOperators
abbrev World (N : ℕ) := Fin N → Bool
variable {N : ℕ}

def sign (t : ℕ) (w : World N) : ℝ :=
  if h : t < N then (if w ⟨t,h⟩ then 1 else -1) else 0

def toggle (t : ℕ) (w : World N) : World N :=
  fun i => if i.val = t then !(w i) else w i

theorem invol (t : ℕ) : Function.Involutive (toggle (N:=N) t) := by
  intro w
  funext i
  by_cases h : i.val = t <;> simp [toggle,h]

theorem flip_sign {t : ℕ} (h : t < N) (w : World N) :
    sign t (toggle t w) = -sign t w := by
  simp [sign,h,toggle]
  split <;> simp_all

theorem prev {i t : ℕ} (hi : i < t) (w : World N) :
    sign i (toggle t w) = sign i w := by
  by_cases h : i < N <;> simp [sign,h,toggle,hi.ne]

theorem fair {t : ℕ} (h : t < N) (f : World N → ℝ)
    (hf : ∀ w, f (toggle t w) = f w) : (𝔼 w, f w * sign t w) = 0 := by
  have he := Fintype.expect_equiv (invol (N:=N) t).toPerm
    (fun w => f w * sign t w) (fun w => -(f w * sign t w)) (by
      intro w
      change _ = -(f (toggle t w) * sign t (toggle t w))
      rw [hf,flip_sign h,mul_neg,neg_neg])
  rw [expect_neg_distrib] at he
  linarith

def walk (b m : ℕ) (w : World N) := ∑ i ∈ range m, sign (b+i) w

theorem walk_fixed (b m : ℕ) (w : World N) :
    walk b m (toggle (b+m) w) = walk b m w := by
  apply sum_congr rfl
  intro i hi
  exact prev (Nat.add_lt_add_left (mem_range.mp hi) b) w

theorem sign_sq {i : ℕ} (h : i < N) (w : World N) : sign i w ^ 2 = 1 := by
  simp only [sign,dif_pos h]
  split <;> norm_num

theorem moments (b m : ℕ) (h : b+m ≤ N) :
    (𝔼 w : World N, walk b m w ^ 2) = (m:ℝ) ∧
    (𝔼 w : World N, walk b m w ^ 4) = 3*(m:ℝ)^2-2*m := by
  induction m with
  | zero => simp [walk]
  | succ n ih =>
    obtain ⟨h2,h4⟩ := ih (by omega)
    have ht : b+n<N := by omega
    have step (w : World N) : walk b (n+1) w = walk b n w + sign (b+n) w :=
      sum_range_succ _ _
    have e2 (w : World N) : walk b (n+1) w ^ 2 =
        walk b n w ^ 2 + 1 + (2 * walk b n w) * sign (b+n) w := by
      rw [step]; nlinarith [sign_sq ht w]
    have e4 (w : World N) : walk b (n+1) w ^ 4 =
        walk b n w ^ 4 + 6 * walk b n w ^ 2 + 1 +
          (4 * walk b n w ^ 3 + 4 * walk b n w) * sign (b+n) w := by
      rw [step]
      have hs := sign_sq ht w
      linear_combination (6 * walk b n w ^ 2 + 4 * walk b n w * sign (b+n) w +
        sign (b+n) w ^ 2 + 1) * hs
    have t2 := fair ht (fun w => 2 * walk b n w) (fun w => by simp only [walk_fixed])
    have t4 := fair ht (fun w => 4 * walk b n w ^ 3 + 4 * walk b n w)
      (fun w => by simp only [walk_fixed])
    constructor
    · simp_rw [e2]
      rw [expect_add_distrib,expect_add_distrib,t2,h2,expect_const univ_nonempty]
      push_cast; ring
    · simp_rw [e4]
      rw [expect_add_distrib,expect_add_distrib,expect_add_distrib,t4,h4,
        ← mul_expect,h2,expect_const univ_nonempty]
      push_cast; ring


theorem abs_walk (b m : ℕ) (hm : 0 < m) (h : b+m ≤ N) :
    Real.sqrt ((m:ℝ)/3) ≤ 𝔼 w : World N, |walk b m w| := by
  obtain ⟨h2,h4⟩ := moments b m h
  let a := Real.sqrt ((m:ℝ)/3)
  have ha : 0 < a := by unfold a; positivity
  have hs : (m:ℝ) = 3*a^2 := by
    unfold a
    rw [Real.sq_sqrt (by positivity)]
    ring
  have poly (x : ℝ) : 27*a^2*x^2-x^4 ≤ 54*a^3*|x| := by
    have hv := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-3*a)))
      (show 0 ≤ |x|+6*a by positivity)
    have hv' : 27*a^2*|x|^2-|x|^4 ≤ 54*a^3*|x| := by linarith
    rw [show |x|^4 = x^4 by rw [show |x|^4 = (|x|^2)^2 by ring,sq_abs]; ring] at hv'
    simpa only [sq_abs] using hv'
  have hb := expect_le_expect (s:=univ) (fun (w : World N) _ => poly (walk b m w))
  rw [expect_sub_distrib,← mul_expect,← mul_expect,h2,h4,hs] at hb
  apply le_of_mul_le_mul_left _ (show 0 < 54*a^3 by positivity)
  change 54*a^3*a ≤ _
  linarith [sq_nonneg a]

def causal (x : ℕ → World N → ℝ) : Prop :=
  ∀ t j, t ≤ j → j < N → ∀ w, x t (toggle j w) = x t w

def noise (x : ℕ → World N → ℝ) (n : ℕ) (w : World N) :=
  ∑ i ∈ range n, x i w * sign i w

theorem noise_moments (x : ℕ → World N → ℝ) (hx : causal x)
    (hb : ∀ i w, |x i w| ≤ 1) (n : ℕ) (hn : n ≤ N) :
    (𝔼 w, noise x n w) = 0 ∧ (𝔼 w, noise x n w ^ 2) ≤ (n:ℝ) := by
  induction n with
  | zero => simp [noise]
  | succ n ih =>
    obtain ⟨h0,h2⟩ := ih (by omega)
    have ht : n < N := hn
    have step (w : World N) : noise x (n+1) w = noise x n w + x n w * sign n w :=
      sum_range_succ _ _
    have e (w : World N) : noise x (n+1) w ^ 2 ≤
        noise x n w ^ 2 + 1 + (2 * noise x n w * x n w) * sign n w := by
      rw [step,add_sq,mul_pow,sign_sq ht]
      have ht' := abs_le.mp (hb n w)
      nlinarith [mul_nonneg (sub_nonneg.mpr ht'.2) (show 0 ≤ x n w + 1 by linarith)]
    have eq : ∀ w, noise x n (toggle n w) = noise x n w := by
      intro w
      apply sum_congr rfl
      intro i hi
      rw [hx i n (mem_range.mp hi).le ht,prev (mem_range.mp hi)]
    have t2 := fair ht (fun w => 2 * noise x n w * x n w)
      (fun w => by simp only [eq, hx n n le_rfl ht])
    constructor
    · simp_rw [step]
      rw [expect_add_distrib,h0,fair ht (x n) (hx n n le_rfl ht),add_zero]
    · refine (expect_le_expect (fun w _ => e w)).trans ?_
      rw [expect_add_distrib,expect_add_distrib,t2,expect_const univ_nonempty]
      push_cast; linarith
