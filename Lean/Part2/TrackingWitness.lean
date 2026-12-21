import Part2.TrackingBlocks
noncomputable section
namespace Part2.TrackingLower
open Finset
open scoped BigOperators
variable {N : ℕ}

/-- Cost averaged over a distribution with mass (1+x)/2 on arm one. -/
def paid (B x s : ℝ) := (1+x)/2 * (B*(1+s)/2) + (1-x)/2 * (B*(1-s)/2)

theorem paid_eq (B x s : ℝ) : paid B x s = B/2 * (1 + x*s) := by
  unfold paid; ring

/-- The comparator selects a single sign per block, hence at most q-1 switches. -/
def best (d : ℝ) : ℝ := if 0 ≤ d then -1 else 1

theorem best_is_arm (d : ℝ) : best d = -1 ∨ best d = 1 := by
  unfold best; split <;> simp

theorem best_cost (d : ℝ) : best d * d = -|d| := by
  unfold best
  split
  · rename_i h; rw [abs_of_nonneg h]; ring
  · rename_i h; rw [abs_of_neg (lt_of_not_ge h)]; ring

def gap (B : ℝ) (q m : ℕ) (x : ℕ → World N → ℝ) (w : World N) : ℝ :=
  ∑ b ∈ range q, ∑ i ∈ range m,
    (paid B (x (b*m+i) w) (sign (b*m+i) w) -
      paid B (best (walk (b*m) m w)) (sign (b*m+i) w))

theorem gap_eq (B : ℝ) (q m : ℕ) (x : ℕ → World N → ℝ) (w : World N) :
    gap B q m x w = B/2 * score q m x w := by
  have block (b : ℕ) :
      (∑ i ∈ range m, (paid B (x (b*m+i) w) (sign (b*m+i) w) -
        paid B (best (walk (b*m) m w)) (sign (b*m+i) w))) =
        B/2 * (|walk (b*m) m w| +
          ∑ i ∈ range m, x (b*m+i) w * sign (b*m+i) w) := by
    simp_rw [paid_eq]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum]
    change _ - B/2 * (_ + best _ * walk (b*m) m w) = _
    rw [best_cost]; ring
  induction q with
  | zero => simp [gap,score,advantage,noise]
  | succ q ih =>
    unfold gap at *
    unfold score advantage noise at *
    rw [sum_range_succ,ih,block,Nat.succ_mul,sum_range_succ (fun b => |walk (b*m) m w|),
      sum_range_add]
    ring

theorem time_scale (q m : ℕ) (h : N ≤ 2*(q*m)) (B : ℝ) (hB : 0 ≤ B) :
    B / (2*Real.sqrt 6) * Real.sqrt ((N:ℝ)*q) ≤ B/2 * target q m := by
  have v : (N:ℝ) ≤ 2*(q*(m:ℝ)) := by exact_mod_cast h
  have w : Real.sqrt ((N:ℝ)*q) ≤ Real.sqrt 6 * target q m := by
    unfold target
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) q)]
  calc
    _ ≤ B / (2*Real.sqrt 6) * (Real.sqrt 6 * target q m) :=
      mul_le_mul_of_nonneg_left w (by positivity)
    _ = _ := by have hp : 0 < Real.sqrt 6 := by positivity
                field_simp

theorem lower_bound {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (x : Seed → ℕ → World N → ℝ) (hx : ∀ u, causal (x u))
    (hb : ∀ u i w, |x u i w| ≤ 1) (s : ℕ) (hs : s < N)
    (B : ℝ) (hB : 0 < B) :
    let q := s+1
    let m := N/q
    let a := B/(2*Real.sqrt 6)*Real.sqrt ((N:ℝ)*q)
    (∃ w, (1:ℝ)/48 ≤ 𝔼 u, hit a (gap B q m (x u) w)) ∧
    (∃ w, a ≤ 𝔼 u, gap B q m (x u) w) := by
  intro q m a
  have hq : 0 < q := Nat.succ_pos _
  have hm : 0 < m := Nat.div_pos hs hq
  have hle : q*m ≤ N := Nat.mul_div_le _ _
  have hn : N ≤ 2*(q*m) := by
    have hmod := Nat.mod_lt N hq
    have hadd : N%q + q*m = N := Nat.mod_add_div _ _
    have l : q ≤ q*m := by simpa using Nat.mul_le_mul_left q (show 1 ≤ m from hm)
    omega
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := fixed_environment x hx hb q m hq hm hle
  have ha : a ≤ B/2 * target q m := time_scale q m hn B hB.le
  constructor
  · refine ⟨v,hv.trans (expect_le_expect ?_)⟩
    intro u _
    rw [gap_eq]
    unfold hit
    split
    · rename_i hh
      rw [if_pos (by linarith [mul_le_mul_of_nonneg_left hh hB.le])]
    · split <;> norm_num
  · refine ⟨w,?_⟩
    simp_rw [gap_eq]
    rw [← mul_expect]
    exact ha.trans (mul_le_mul_of_nonneg_left hw (by positivity))
end Part2.TrackingLower
