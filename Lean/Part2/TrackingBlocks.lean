import Part2.TrackingLower
noncomputable section
namespace Part2.TrackingLower
open Finset
open scoped BigOperators
variable {N : ℕ}

def advantage (q m : ℕ) (w : World N) :=
  ∑ b ∈ range q, |walk (b*m) m w|

def score (q m : ℕ) (x : ℕ → World N → ℝ) (w : World N) :=
  advantage q m w + noise x (q*m) w

def target (q m : ℕ) : ℝ := q * Real.sqrt ((m:ℝ)/3)

theorem advantage_bounds (q m : ℕ) (hm : 0 < m) (h : q*m ≤ N) :
    target q m ≤ (𝔼 w : World N, advantage q m w) ∧
    (𝔼 w : World N, advantage q m w ^ 2) ≤ (q:ℝ)^2*m := by
  have within (b : ℕ) (hb : b ∈ range q) : b*m+m ≤ N := by
    rw [← Nat.succ_mul]
    exact le_trans (Nat.mul_le_mul_right m (mem_range.mp hb)) h
  constructor
  · unfold advantage
    rw [expect_sum_comm]
    calc
      _ = ∑ _b ∈ range q, Real.sqrt ((m:ℝ)/3) := by simp [target]
      _ ≤ _ := sum_le_sum fun b hb => abs_walk _ _ hm (within b hb)
  · have pw (w : World N) : advantage q m w ^ 2 ≤
        (q:ℝ) * ∑ b ∈ range q, walk (b*m) m w ^ 2 := by
      simpa [advantage,sq_abs] using
        sum_mul_sq_le_sq_mul_sq (range q) (fun _ => (1:ℝ)) (fun b => |walk (b*m) m w|)
    refine (expect_le_expect (fun w _ => pw w)).trans ?_
    rw [← mul_expect,expect_sum_comm]
    have eq : (∑ b ∈ range q, 𝔼 w : World N, walk (b*m) m w ^ 2) =
        ∑ _b ∈ range q, (m:ℝ) :=
      sum_congr rfl fun b hb => (moments _ _ (within b hb)).1
    rw [eq,sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem score_bounds (x : ℕ → World N → ℝ) (hx : causal x)
    (hb : ∀ i w, |x i w| ≤ 1) (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (h : q*m ≤ N) :
    target q m ≤ (𝔼 w, score q m x w) ∧
    (𝔼 w, score q m x w ^ 2) ≤ 12 * target q m ^ 2 := by
  obtain ⟨e,e2⟩ := advantage_bounds q m hm h
  obtain ⟨z,z2⟩ := noise_moments x hx hb _ h
  constructor
  · unfold score
    rw [expect_add_distrib,z,add_zero]
    exact e
  · have pw (w : World N) : score q m x w ^ 2 ≤
        2 * advantage q m w ^ 2 + 2 * noise x (q*m) w ^ 2 := by
      unfold score; linarith [sq_nonneg (advantage q m w - noise x (q*m) w)]
    refine (expect_le_expect (fun w _ => pw w)).trans ?_
    rw [expect_add_distrib,← mul_expect,← mul_expect]
    unfold target
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    push_cast at z2
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have le := mul_le_mul_of_nonneg_right hq' (show 0 ≤ (q:ℝ)*m by positivity)
    linarith

open Classical in
def hit (a v : ℝ) : ℝ := if a/2 ≤ v then 1 else 0

theorem tail {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → ℝ) (a : ℝ)
    (ha : 0 < a) (h1 : a ≤ 𝔼 w, Y w) (h2 : (𝔼 w, Y w ^ 2) ≤ 12*a^2) :
    (1:ℝ)/48 ≤ 𝔼 w, hit a (Y w) := by
  have p (w : Ω) :
      48*a*Y w ≤ 24*a^2 + Y w ^ 2 + 576*a^2 * hit a (Y w) := by
    unfold hit
    split
    · linarith [sq_nonneg (Y w - 24*a),sq_nonneg a]
    · rename_i h
      nlinarith [sq_nonneg (Y w), mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.le]
  have he := expect_le_expect (s:=univ) (fun w _ => p w)
  rw [← mul_expect,expect_add_distrib,expect_add_distrib,expect_const univ_nonempty,
    ← mul_expect] at he
  apply le_of_mul_le_mul_left _ (show 0 < 576*a^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left h1 ha.le]

theorem fixed_environment {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (x : Seed → ℕ → World N → ℝ) (hx : ∀ u, causal (x u))
    (hb : ∀ u i w, |x u i w| ≤ 1)
    (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (h : q*m ≤ N) :
    (∃ w, (1:ℝ)/48 ≤ 𝔼 u, hit (target q m) (score q m (x u) w)) ∧
    (∃ w, target q m ≤ 𝔼 u, score q m (x u) w) := by
  have step (f : Seed → World N → ℝ) (a : ℝ) (hf : ∀ u, a ≤ 𝔼 w, f u w) :
      ∃ w, a ≤ 𝔼 u, f u w := by
    obtain ⟨w,_,best⟩ := exists_max_image univ (fun w => 𝔼 u, f u w) univ_nonempty
    refine ⟨w,?_⟩
    have he : a ≤ 𝔼 u, 𝔼 v, f u v := le_expect univ_nonempty (fun u _ => hf u)
    rw [expect_comm] at he
    exact he.trans (expect_le univ_nonempty best)
  have both := fun u => score_bounds _ (hx u) (hb u) q m hq hm h
  constructor
  · apply step (fun u w => hit (target q m) (score q m (x u) w))
    intro u
    exact tail _ _ (by unfold target; positivity) (both u).1 (both u).2
  · exact step (fun u w => score q m (x u) w) _ (fun u => (both u).1)
