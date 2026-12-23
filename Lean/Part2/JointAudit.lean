import Part2.JointUnit
import Part2.JointSG
import Part2.JointCounter
import Part2.JointEntry
import Part2.QCoordination

namespace Part2.JointECND
open Finset
/-- Stop using the corrected charges. Their excess above the original
    charge can accumulate even after forecasts stop. The original charge is
    zero on all disabled rounds. -/
theorem corrected_stop (u v : ℕ → ℝ) {W B g : ℝ} (hw : 0 ≤ W)
    (hb : 0 ≤ B) (hg : 0 ≤ g) (small : ∀ n, u n ≤ 2*W)
    (gap : ∀ n, u n - v n ≤ 2*g)
    (off : ∀ n, B ≤ ∑ t ∈ range n, v t → u n ≤ 0) (T : ℕ) :
    ∑ t ∈ range T, u t ≤ B + 2*W + 2*g*T := by
  induction T with
  | zero => simp;linarith
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases hn : B ≤ ∑ t ∈ range n,v t
    · linarith [off n hn]
    · have h := sum_le_sum (s:=range n) (fun i _ => gap i)
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
      linarith [small n]

theorem charge_budget {U W T : ℝ} (hw : 0 ≤ W) (ht : 1 ≤ T)
    (hu : U = 4*W*Real.sqrt T) :
    W*Real.sqrt T + 2*W ≤ 3*U/4 := by
  have hs : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt ht
  nlinarith

end Part2.JointECND
