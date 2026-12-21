import Part2.TrackingRandomized
import SwitchingRuns

noncomputable section
open Finset
namespace Part2.TrackingLower
variable {N : ℕ}

def comparator (s m : ℕ) (w : World N) (t : ℕ) :=
  best (walk ((min (t/m) s)*m) m w)

theorem switch_budget (s m : ℕ) (w : World N) :
    ((range (N-1)).filter (fun t => comparator s m w (t+1) ≠ comparator s m w t)).card ≤ s := by
  classical
  have hi (n : ℕ) : SwitchingRuns.runIndex (comparator s m w) n ≤ min (n/m) s := by
    induction n with
    | zero => simp [SwitchingRuns.runIndex]
    | succ n ih =>
      have hn : min (n/m) s ≤ min ((n+1)/m) s :=
        min_le_min (Nat.div_le_div_right (Nat.le_succ _)) le_rfl
      rw [SwitchingRuns.runIndex]
      split
      · omega
      · rename_i hh
        have hne : min (n/m) s ≠ min ((n+1)/m) s := by
          intro he
          apply hh
          unfold comparator
          rw [he]
        omega
  rw [← SwitchingRuns.runIndex_eq_actual_changes]
  exact (hi _).trans (min_le_right _ _)

theorem flatten_blocks (f : ℕ → ℝ) (q m : ℕ) :
    ∑ t ∈ range (q*m), f t = ∑ b ∈ range q, ∑ i ∈ range m, f (b*m+i) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem gap_on_path (s m : ℕ) (h : (s+1)*m ≤ N)
    (B : ℝ) (x : ℕ → World N → ℝ) (w : World N) :
    gap B (s+1) m x w =
    ∑ t ∈ range N, (if t < (s+1)*m then
      paid B (x t w) (sign t w) - paid B (comparator s m w t) (sign t w) else 0) := by
  rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s:=Ico ((s+1)*m) N)
    (fun i hi => if_neg (not_lt.mpr (mem_Ico.mp hi).1)),add_zero,flatten_blocks]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hb' := mem_range.mp hb
  have hb0 : b*m+i < (s+1)*m := by
    have hv := Nat.mul_le_mul_right m hb'
    rw [Nat.succ_mul] at hv
    omega
  have he : (b*m+i)/m=b := by
    have hm : 0 < m := by omega
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hi',zero_add]
  rw [if_pos hb0]
  simp only [comparator,he,min_eq_left (Nat.le_of_lt_succ hb')]

end Part2.TrackingLower
