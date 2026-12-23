import Part2.JointRate
noncomputable section
open Finset Real
namespace Part2.JointECND
set_option maxHeartbeats 3600000

/-- Common learning rate. Z includes the active set at each round; the last
    value stops immediately before removal. In the application with n>0, born (n-1) is therefore zero. -/
theorem A6 (n : ℕ) (w Z x shift cost u ψ born : ℕ → ℝ)
    {η : ℝ} (he : 0 < η) (hw : ∀ t, 0 < w t) (hz : ∀ t, 0 < Z t)
    (update : ∀ t < n, w (t+1) = w t * exp (η*(x t+shift t)))
    (mass : ∀ t < n, (1-born t)*Z (t+1) ≤ Z t * exp (η*shift t + ψ t))
    (active : ∀ t < n, born t < 1)
    (charge : ∀ t < n, cost t ≤ x t + u t) (endWeight : w n ≤ Z n) :
    ∑ i ∈ range n, cost i ≤ (∑ i ∈ range n, u i) +
      (log (Z 0 / w 0) + (∑ i ∈ range n, ψ i) +
      ∑ i ∈ range n, log (1/(1-born i))) / η := by
  rw [log_div (hz _).ne' (hw _).ne']
  refine entry_bound n (fun t => log (w t)) (fun t => log (Z t)) x ψ cost u shift
    (fun i => log (1/(1-born i))) η he ?_ ?_ charge (log_le_log (hw _) endWeight)
  · intro i hi
    dsimp only
    rw [update i hi,log_mul (hw _).ne' (exp_pos _).ne',log_exp]
    ring
  · intro i hi
    dsimp only
    have hp : 0 < 1-born i := sub_pos.mpr (active i hi)
    have h := log_le_log (mul_pos hp (hz _)) (mass i hi)
    rw [log_mul hp.ne' (hz _).ne',log_mul (hz _).ne' (exp_pos _).ne',log_exp] at h
    rw [one_div,log_inv]
    linarith

theorem mass_before_entry {E : Type*} [Fintype E] [Nonempty E]
    (w x : E → ℝ) (η shift : ℝ) (hw : ∀ i, 0 < w i) :
    let Z := ∑ i, w i
    let ψ := log (∑ i, (w i / Z) * exp (η * x i))
    (∑ i, w i * exp (η*(x i+shift))) = Z * exp (η*shift + ψ) := by
  dsimp only
  have hp := sum_pos (s:=univ) (fun i _ => hw i) univ_nonempty
  have hq := sum_pos (s:=univ) (fun i _ => mul_pos (div_pos (hw i) hp) (exp_pos (η*x i))) univ_nonempty
  rw [exp_add,exp_log hq,mul_left_comm, mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_add,exp_add,← mul_assoc (∑ i,w i),mul_div_cancel₀ _ hp.ne']
  ring

theorem block_expert (n : ℕ) (w Z x shift cost u : ℕ → ℝ)
    {η U T F : ℝ} (he : 0 < η) (hu : U = 1/η) (_ht : 0<T)
    (hw : ∀ t, 0 < w t) (hz : ∀ t, 0 < Z t)
    (update : ∀ t < n, w (t+1) = w t * exp (η*(x t+shift t)))
    (mass : ∀ t < n, Z (t+1) ≤ Z t * exp (η*shift t + 1/T))
    (charge : ∀ t < n, cost t ≤ x t + u t) (endWeight : w n ≤ Z n)
    (prior : w 0 = 1/F) (start : log (Z 0) ≤ 2) :
    ∑ i ∈ range n, cost i ≤ (∑ i ∈ range n, u i) +
       U * (log F + 2 + (n:ℝ)/T) := by
  have h := A6 n w Z x shift cost u (fun _ => 1/T) (fun _ => 0) he hw hz update
    (fun i hi => by simpa using mass i hi) (fun _ _ => zero_lt_one) charge endWeight
  rw [log_div (hz _).ne' (hw _).ne',prior,one_div,log_inv] at h
  simp only [sub_zero,div_one,log_one,sum_const_zero,add_zero,sum_const,card_range,nsmul_eq_mul] at h
  rw [hu,one_div,mul_comm η⁻¹,← div_eq_mul_inv]
  refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ he.le))
  rw [← mul_div_assoc,mul_one]
  linarith

theorem block_total {J : Type*} (s : Finset J) (cost charge length extra : J → ℝ)
    (U W F m T switches len : ℝ) (ht : 0<T)
    (count : (s.card:ℝ) = m) (duration : ∑ j ∈ s, length j = T)
    (spend : ∑ j ∈ s, charge j ≤ 3*U/4)
    (switches_in_blocks : ∑ j ∈ s, extra j ≤ 4*W*switches*len)
    (localCap : ∀ j ∈ s, cost j ≤ charge j + U*(log F+2+length j/T) + extra j) :
    ∑ j ∈ s, cost j ≤ U*(m*(log F+2)+1)+4*W*switches*len+3*U/4 := by
  have h := sum_le_sum localCap
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,← sum_div,duration,
      div_self ht.ne',sum_const,nsmul_eq_mul,count] at h
  linarith
end Part2.JointECND
