import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Deterministic joint ECND inequalities. Observation and confidence events
   are external hypotheses. All scores and weights are exact real numbers. -/
noncomputable section
namespace Part2.JointECND
open Finset Real
variable {ι : Type*}

theorem rowBound {s g b a : ℝ} (hc : s ≤ a)
    (ht : g ≤ s - b) : g + b ≤ a := by linarith

theorem price_stop {old price budget W : ℝ} (hold : old ≤ budget + 2 * W)
    (hsmall : price ≤ 2 * W) (hoff : budget ≤ old → price ≤ 0) :
    old + price ≤ budget + 2 * W := by
  by_cases h : budget ≤ old
  · linarith [hoff h]
  · linarith

theorem transport (s : Finset ι) (q v : ι → ℝ) (d : ℝ)
    (h : ∀ i ∈ s, 0 ≤ q i) (h1 : ∑ i ∈ s, q i = 1)
    (hv : ∀ i ∈ s, v i ≤ d) : ∑ i ∈ s, q i * v i ≤ d := by
  calc
    _ ≤ ∑ i ∈ s, q i * d := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (h i hi)
    _ = _ := by rw [← sum_mul, h1, one_mul]

theorem rem (z b : ℝ) (hz : |z| ≤ 1) (hz2 : z^2 ≤ b) :
    exp z ≤ 1 + z + b := by
  have h := (abs_le.mp (Real.exp_bound hz (n := 2) (by decide))).2
  norm_num [sum_range_succ, Nat.factorial, sq_abs] at h
  nlinarith [sq_nonneg z]

theorem growth (s : Finset ι) (q x shift : ι → ℝ) (b d : ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hn : ∑ i ∈ s, q i = 1)
    (hc : ∑ i ∈ s, q i * x i = 0)
    (hu : ∀ i ∈ s, |x i| ≤ 1)
    (hv : ∀ i ∈ s, (x i)^2 ≤ b) (hs : ∀ i ∈ s, shift i ≤ d) :
    ∑ i ∈ s, q i * exp (x i + shift i) ≤ exp (b + d) := by
  calc
    _ ≤ ∑ i ∈ s, (q i * (1 + x i + b)) * exp d := by
      apply sum_le_sum
      intro i hi
      rw [exp_add, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (rem _ _ (hu i hi) (hv i hi)) (hq i hi))
        (exp_le_exp.mpr (hs i hi)) (exp_pos _).le
        (mul_nonneg (hq i hi) ((exp_pos _).le.trans (rem _ _ (hu i hi) (hv i hi))))
    _ = (1 + b) * exp d := by
      simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul, hn, hc, one_mul, add_zero]
    _ ≤ _ := by
      rw [exp_add, add_comm 1]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp b) (exp_pos d).le

theorem segment {loss excess correction price logStart logEnd growthCost eta : ℝ}
    (hr : loss ≤ excess + price)
    (hw : logEnd = logStart + eta * (excess + correction))
    (h : logEnd ≤ growthCost) (he : 0 < eta) :
    loss ≤ (growthCost - logStart) / eta - correction + price := by
  have aux : excess + correction ≤ (growthCost - logStart) / eta := by
    apply (le_div_iff₀ he).mpr
    nlinarith
  linarith

theorem rate {T u L beta H : ℝ}
    (hu : u*u=T) (hp : 0 < u)
    (h : H ≤ L*T) (hb : 0 ≤ beta) (hscale : beta*L*u ≤ 1) :
    beta * H ≤ u := by
  calc
    _ ≤ beta * (L*T) := mul_le_mul_of_nonneg_left h hb
    _ = (beta*L*u)*u := by rw [← hu]; ring
    _ ≤ 1*u := mul_le_mul_of_nonneg_right hscale hp.le
    _ = u := one_mul _

theorem constant_example {q1 q2 q3 : ℝ} (hs : q1 + q2 + q3 = 1)
    (h1 : q1 ≤ 2*q3) (h2 : q2 ≤ 2*q3) :
    q2/4 - q3 ≤ -(1/10 : ℝ) := by linarith

theorem grid {cost sumCharge init rems eta : ℝ} (he : 0 < eta)
    (h : eta * (cost - sumCharge) ≤ init + rems) :
    cost ≤ (init + rems)/eta + sumCharge := by
  have h' := (le_div_iff₀ he).mpr (show (cost - sumCharge)*eta ≤ init + rems by
    rw [mul_comm]; exact h)
  linarith

theorem segment_log {loss excess corr price w0 w1 W1 eta : ℝ}
    (h0 : 0 < w0) (hs : 0 < eta) (hw : w1 = w0 * exp (eta * (excess + corr)))
    (hf : w1 ≤ W1) (hc : loss ≤ excess + price) :
    loss ≤ (log W1 - log w0) / eta - corr + price := by
  have h1 : 0 < w1 := hw.symm ▸ mul_pos h0 (exp_pos _)
  apply segment (excess := excess) (logEnd := log w1) hc _ (log_le_log h1 hf) hs
  rw [hw, log_mul h0.ne' (exp_pos _).ne', log_exp]

theorem path (s : Finset ι) (r charge neg : ι → ℝ)
    (cost upper budget exposure : ℝ)
    (hr : ∀ i ∈ s, r i ≤ cost + charge i + neg i)
    (hu : ∑ i ∈ s, charge i ≤ budget)
    (hv : ∑ i ∈ s, neg i ≤ exposure)
    (hn : (s.card : ℝ) * cost ≤ upper) :
    ∑ i ∈ s, r i ≤ upper + budget + exposure := by
  have h := sum_le_sum hr
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  linarith

theorem block_cancel {l x a w z eta c : ℝ} (hp : 0 < eta)
    (h : w + eta * (x+c) ≤ z + eta*c + a)
    (hr : l ≤ x) : l ≤ (z-w+a)/eta := by
  apply (le_div_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hr hp.le]

theorem counter_bound {low high bad total : ℝ}
    (h : high ≤ 20*low) (h2 : total ≤ 3*exp 1*high)
    (hl : low ≤ bad) (hp : 0 < total) :
    1 / (240 * exp 1) ≤ (bad/total)/4 := by
  rw [div_right_comm, div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_le_mul_of_nonneg_left h (exp_pos 1).le,
             mul_le_mul_of_nonneg_left hl (exp_pos 1).le]

/-- Active weights at entry; A6 allows arbitrary priors and a common positive rate. -/
theorem entry_bound (n : ℕ) (w z x delta cost price shift arrival : ℕ → ℝ)
    (eta : ℝ) (hp : 0 < eta)
    (hw : ∀ i < n, w (i+1) - w i = eta*(x i + shift i))
    (hz : ∀ i < n, z (i+1) - z i ≤ eta*shift i + delta i + arrival i)
    (hc : ∀ i < n, cost i ≤ x i + price i)
    (hf : w n ≤ z n) :
    ∑ i ∈ range n, cost i ≤ (∑ i ∈ range n, price i) +
      (z 0 - w 0 + (∑ i ∈ range n, delta i) + ∑ i ∈ range n, arrival i)/eta := by
  have step : ∀ i ∈ range n, eta*(cost i-price i) ≤
      (w (i+1)-w i) - (z (i+1)-z i) + delta i + arrival i := by
    intro i hi
    have h := mem_range.mp hi
    nlinarith [hw i h, hz i h, mul_le_mul_of_nonneg_left (hc i h) hp.le]
  have hs := sum_le_sum step
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    sum_sub_distrib, sum_range_sub, sum_range_sub] at hs
  apply (sub_le_iff_le_add'.mp _)
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm]
  linarith

theorem action_mgf (W lam : ℝ) :
    (lam^2 * (4*W)^2) / 8 = 2 * lam^2 * W^2 := by ring

/-- Both path reductions. The realized version uses an action error and twice the
    excess radius. The pseudo-regret version sets its action error to zero.
    For Q, corr includes the additional centered action term. -/
theorem add_errors (s : Finset ι)
    (cost surrogate action priv quant corr extra : ι → ℝ)
    {B A E C : ℝ}
    (step : ∀ i ∈ s, cost i ≤ surrogate i + corr i + action i + priv i + extra i + quant i)
    (hB : ∑ i ∈ s, surrogate i ≤ B)
    (hA : ∑ i ∈ s, action i ≤ A)
    (hE : ∑ i ∈ s, quant i ≤ E)
    (hC : ∑ i ∈ s, corr i ≤ C) :
    ∑ i ∈ s, cost i ≤ B + A + E + C + ∑ i ∈ s, (priv i + extra i) := by
  have h := sum_le_sum step
  simp only [sum_add_distrib] at h ⊢
  linarith

theorem private_pair (s : Finset ι) (p err r : ι → ℝ) {eps : ℝ}
    (hn : ∑ j ∈ s, p j = 1) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hc : ∀ j ∈ s, |err j| ≤ r j + eps) :
    -eps ≤ ∑ j ∈ s, p j * (err j + r j) ∧
    ∑ j ∈ s, p j * (err j + r j) ≤ 2 * ∑ j ∈ s, p j * r j + eps := by
  have h1 : ∑ j ∈ s, p j * (-eps) = -eps := by rw [← sum_mul, hn, one_mul]
  have h2 : ∑ j ∈ s, p j * (2 * r j + eps) = 2 * ∑ j ∈ s, p j * r j + eps := by
    have hm (j : ι) : p j * (2*r j+eps) = 2*(p j*r j) + p j*eps := by ring
    simp only [hm, sum_add_distrib]
    rw [← mul_sum, ← sum_mul, hn, one_mul]
  constructor
  · conv_lhs => rw [← h1]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (hc j hj)).1]) (hp j hj)
  · rw [← h2]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (hc j hj)).2]) (hp j hj)
end Part2.JointECND
