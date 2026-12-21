import Part2.Prod

/-! Results for two distinct exponential rules. No experimental settings are changed. -/
noncomputable section
namespace Part2.ExponentialCorrection
open Finset
open scoped BigOperators
variable {E : Type*} [Fintype E]

def step (y : ℝ) := Real.exp (y - y^2)

theorem step_le (y : ℝ) (hy : |y| ≤ 1/2) : step y ≤ 1+y := by
  have hn : -(1/2:ℝ) ≤ y := (abs_le.mp hy).1
  have h := Real.exp_le_exp.mpr (Prod.log_one_add_lower y hn)
  rw [Real.exp_log (by linarith)] at h
  exact h

theorem mass (w y : E → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i, |y i| ≤ 1/2) (hz : ∑ i, w i*y i = 0) :
    (∑ i, w i * step (y i)) ≤ ∑ i, w i := by
  calc
    _ ≤ ∑ i, w i*(1+y i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step_le _ (hy i)) (hw i)
    _ = _ := by simp only [mul_add,mul_one,sum_add_distrib,hz,add_zero]

/-- Sleeping experts have x = 0. This gives the same potential inequality as B22. -/
theorem corrected_budget (n : ℕ) (η : E → ℝ) (w x : ℕ → E → ℝ)
    (hw : ∀ i, 0 < w 0 i) (h0 : ∑ i, w 0 i = 1)
    (update : ∀ t<n, ∀ i, w (t+1) i = w t i * step (η i * x t i))
    (small : ∀ t<n, ∀ i, |η i * x t i| ≤ 1/2)
    (balance : ∀ t<n, ∑ i, w t i*(η i * x t i) = 0) (e : E) :
    (∑ i, w n i) ≤ 1 ∧
    Real.log (w 0 e) + η e * (∑ t ∈ range n, x t e) -
      η e ^ 2 * (∑ t ∈ range n, x t e ^ 2) ≤ 0 := by
  have inv (t : ℕ) (ht : t ≤ n) : (∀ i, 0 < w t i) ∧ (∑ i, w t i) ≤ 1 ∧
      Real.log (w t e) = Real.log (w 0 e) + η e * (∑ j ∈ range t, x j e) -
      η e ^ 2 * (∑ j ∈ range t, x j e ^ 2) := by
    induction t with
    | zero => exact ⟨hw,h0.le,by simp⟩
    | succ t ih =>
      obtain ⟨hp,hs,hl⟩ := ih (by omega)
      have ht' : t<n := ht
      refine ⟨fun i => ?_,?_,?_⟩
      · rw [update t ht']; exact mul_pos (hp i) (Real.exp_pos _)
      · simp_rw [update t ht']
        exact (mass (w t) (fun i => η i * x t i) (fun i => (hp i).le)
          (small t ht') (balance t ht')).trans hs
      · rw [update t ht',step,Real.log_mul (hp e).ne' (Real.exp_pos _).ne',
          Real.log_exp,hl,sum_range_succ,sum_range_succ]
        ring
  obtain ⟨hp,hs,hl⟩ := inv n le_rfl
  refine ⟨hs,?_⟩
  rw [← hl]
  exact Real.log_nonpos (hp e).le
    ((single_le_sum (f:=w n) (fun i _ => (hp i).le) (mem_univ e)).trans hs)

/-- If the good arm's weight in every pair is at most exp(1/2) times
the bad arm's weight, the aggregated wrong-arm probability is bounded below. -/
theorem paired_error (good bad : E → ℝ) (hpos : 0 < ∑ i, (good i + bad i))
    (hpair : ∀ i, good i ≤ Real.exp (1/2) * bad i) :
    1 / (1 + Real.exp (1/2)) ≤ (∑ i, bad i) / ∑ i, (good i + bad i) := by
  rw [div_le_div_iff₀ (by positivity) hpos,one_mul,sum_add_distrib]
  have hs := sum_le_sum (s:=univ) fun i _ => hpair i
  rw [← mul_sum] at hs
  linarith

end Part2.ExponentialCorrection
