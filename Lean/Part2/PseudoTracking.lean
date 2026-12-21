import CNDPhysicalRegret
import SwitchingRuns
import Mathlib.Tactic.Positivity

/-! Pathwise conversion for a single user. The input is an interval bound
on the surrogate regret and the encoded noise, and one total radius budget.
No realized-action residual bound is assumed. -/
noncomputable section
namespace Part2.PseudoTracking
open Finset CNDPhysicalRegret
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem identity (θ a p c e ξ : ι → ℝ) (r : ι → ι → ℝ)
    (z : ℝ) (hp : ∑ j, p j = 1) (k : ι) :
    avg p (physical c θ ξ z) - physical c θ ξ z k =
      avg p (surrogate a p c e r) - surrogate a p c e r k +
      gamma r p - privateDeficit θ a p r k +
      (avg p ξ - ξ k + e k - avg p e) := by
  have h := congrArg (fun f : ι → ℝ => avg p f)
    (funext (fun i => physical_identity θ a p c e ξ r z i k))
  have hd := average_actual_deficit θ a p r hp
  unfold avg at h hd ⊢
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at h
  -- Only pull out quantities constant across the sampled arm.
  simp only [← sum_mul,hp,one_mul] at h
  linarith

theorem excess (θ a p : ι → ℝ) (r : ι → ι → ℝ) (ε : ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1)
    (hc : ∀ i j, |(θ i-θ j)-(a i-a j)| ≤ r i j + ε) (k : ι) :
    -ε ≤ privateDeficit θ a p r k := by
  rw [privateDeficit_expansion θ a p r hp k]
  calc
    -ε = ∑ j, p j * (-ε) := by rw [← sum_mul,hp,one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (hc k j)).1]) (hp0 j)

theorem path_bound (n : ℕ) (θ : ι → ℝ) (a p c e ξ : ℕ → ι → ℝ)
    (r : ℕ → ι → ι → ℝ) (z ε : ℕ → ℝ) (C U Q : ℝ)
    (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hp0 : ∀ t ≤ n, ∀ j, 0 ≤ p t j) (hp : ∀ t ≤ n, ∑ j, p t j = 1)
    (hc : ∀ t ≤ n, ∀ i j, |(θ i-θ j)-(a t i-a t j)| ≤ r t i j + ε t)
    (proxyBound : ∀ l u, Icc l u ⊆ range (n+1) → ∀ k,
      (∑ t ∈ Icc l u, (avg (p t) (surrogate (a t) (p t) (c t) (e t) (r t)) -
        surrogate (a t) (p t) (c t) (e t) (r t) k)) ≤ C * Real.sqrt ((Icc l u).card : ℝ))
    (noiseBound : ∀ l u, Icc l u ⊆ range (n+1) → ∀ k,
      (∑ t ∈ Icc l u, (avg (p t) (ξ t) - ξ t k + e t k - avg (p t) (e t))) ≤
        U * Real.sqrt ((Icc l u).card : ℝ))
    (budget : ∑ t ∈ range (n+1), gamma (r t) (p t) ≤ Q)
    (path : ℕ → ι) :
    (∑ t ∈ range (n+1), (avg (p t) (physical (c t) θ (ξ t) (z t)) -
      physical (c t) θ (ξ t) (z t) (path t))) ≤
    (C+U)*Real.sqrt (((n+1 : ℕ):ℝ) *
      ((((range n).filter (fun t => path (t+1) ≠ path t)).card+1:ℕ):ℝ)) +
      (Q + ∑ t ∈ range (n+1), ε t) := by
  apply SwitchingRuns.all_intervals_to_actual_path n path
    (fun t => physical (c t) θ (ξ t) (z t))
    (fun t => avg (p t) (physical (c t) θ (ξ t) (z t)))
    (fun t => gamma (r t) (p t) + ε t) (C+U) _ (add_nonneg hC hU)
  · intro l u hsub k
    let loss := fun t => surrogate (a t) (p t) (c t) (e t) (r t)
    calc
      _ ≤ ∑ t ∈ Icc l u, ((avg (p t) (loss t) - loss t k) +
          (avg (p t) (ξ t) - ξ t k + e t k - avg (p t) (e t)) +
          (gamma (r t) (p t) + ε t)) := by
        apply sum_le_sum
        intro t ht
        have htn : t ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (hsub ht))
        rw [identity θ (a t) (p t) (c t) (e t) (ξ t) (r t) (z t) (hp t htn)]
        unfold loss
        linarith [excess θ (a t) (p t) (r t) (ε t) (hp0 t htn) (hp t htn) (hc t htn) k]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,add_mul]
        exact add_le_add_right (add_le_add (proxyBound l u hsub k) (noiseBound l u hsub k)) _
  · rw [sum_add_distrib]
    exact add_le_add_right budget _

end Part2.PseudoTracking
