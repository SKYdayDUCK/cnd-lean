import Part2.JointECND
import Part2.QRegret
import Part2.PseudoExpSG
noncomputable section
open Finset Real MeasureTheory
open scoped NNReal
namespace Part2.JointECND
open CNDPayment QRegret
set_option maxHeartbeats 3400000

/- One realized trajectory, with local time indexed from zero. A1 is imposed only on
   active experts. The envelope is a genuine infimum over all finite covers. -/
structure Bank (E K : Type*) where
  active : ℕ → E → Prop
  arm : E → K
  eta : E → ℝ
  pos : ∀ e, 0 < eta e
  weight : ℕ → E → ℝ
  positive : ∀ t e, 0 < weight t e
  score : ℕ → K → ℝ
  common : ℕ → ℝ
  charge : ℕ → ℝ
  update : ∀ t e, active t e → weight (t+1) e = weight t e *
    exp (eta e * (score t (arm e) + common t))
  full : ∀ k, ∃ e, arm e = k ∧ ∀ t, active t e

namespace Bank
variable {E K : Type*} [Fintype E] (b : Bank E K)
def total (t : ℕ) := ∑ e, b.weight t e
def inc (t : ℕ) := log (b.total (t+1)) - log (b.total t)
def piece (u n : ℕ) (e : E) :=
  (log (b.total u) - log (b.weight u e) + ∑ i ∈ range n, b.inc (u+i)) / b.eta e +
    ∑ i ∈ range n, (b.charge (u+i) - b.common (u+i))

inductive Cover (k : K) : ℕ → ℕ → ℝ → Prop
  | single (u n : ℕ) (e : E) (ha : b.arm e = k)
      (h : ∀ i < n, b.active (u+i) e) : Cover k u n (b.piece u n e)
  | merge {u n m : ℕ} {A B : ℝ} : Cover k u n A → Cover k (u+n) m B →
      Cover k u (n+m) (A+B)

def envelope (k : K) (u n : ℕ) := sInf {C | b.Cover k u n C}
def adjusted (t : ℕ) (k : K) := b.score t k + b.charge t

theorem mass_end (u n : ℕ) :
    ∑ i ∈ range n, b.inc (u+i) = log (b.total (u+n)) - log (b.total u) := by
  simpa [inc,Nat.add_assoc] using sum_range_sub (fun i => log (b.total (u+i))) n

theorem segmentA3 (u n : ℕ) (e : E) (h : ∀ i < n, b.active (u+i) e) :
    ∑ i ∈ range n, b.adjusted (u+i) (b.arm e) ≤ b.piece u n e := by
  have heq : ∑ i ∈ range n, b.eta e * (b.score (u+i) (b.arm e) + b.common (u+i)) =
      log (b.weight (u+n) e) - log (b.weight u e) := by
    calc
      _ = ∑ i ∈ range n, (log (b.weight (u+(i+1)) e) - log (b.weight (u+i) e)) := by
        apply sum_congr rfl
        intro i hi
        rw [← Nat.add_assoc, b.update _ _ (h i (mem_range.mp hi)),
          log_mul (b.positive _ _).ne' (exp_pos _).ne',log_exp]
        ring
      _ = _ := by simpa using sum_range_sub (fun i => log (b.weight (u+i) e)) n
  rw [← mul_sum, sum_add_distrib] at heq
  have he : log (b.weight (u+n) e) ≤ log (b.total (u+n)) :=
    log_le_log (b.positive _ _) (single_le_sum (f := b.weight (u+n))
      (fun i _ => (b.positive _ i).le) (mem_univ e))
  unfold piece adjusted
  rw [b.mass_end, sum_add_distrib, sum_sub_distrib]
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ (b.pos e)).mpr
  nlinarith
theorem bound (k : K) (u n : ℕ) :
    ∑ i ∈ range n, b.adjusted (u+i) k ≤ b.envelope k u n := by
  apply le_csInf
  · obtain ⟨e, hk, he⟩ := b.full k
    exact ⟨_,Cover.single u n e hk (fun i _ => he _)⟩
  intro C h
  change b.Cover k u n C at h
  induction h with
  | single u n e hk ha => rw [← hk];exact b.segmentA3 _ _ _ ha
  | @merge u n m A B _ _ h₁ h₂ =>
    rw [sum_range_add]
    simp only [← Nat.add_assoc]
    exact add_le_add h₁ h₂
end Bank

theorem discounted {W x y : ℝ} (hx : |x| ≤ W) (hy : |y| ≤ W) :
    |(7*x+y)/8| ≤ W := by
  rw [abs_le]; rcases abs_le.mp hx with ⟨h1,h2⟩
  rcases abs_le.mp hy with ⟨h3,h4⟩
  constructor <;> linarith

theorem forecast_transfer {g₁ g₂ f₁ f₂ b₁ b₂ W D : ℝ}
    (opt : g₂+f₂-(g₁+f₁) ≥ W) (b : b₁-b₂ ≤ W) (f : f₂-f₁ ≤ D) :
    (g₁+b₁)-(g₂+b₂) ≤ D := by linarith

theorem forecast_span {g₁ g₂ f₁ f₂ b₁ b₂ W : ℝ}
    (opt : |g₂+f₂-(g₁+f₁)| ≤ W) (b : |b₁-b₂| ≤ W) (f : |f₂-f₁| ≤ 2*W) :
    |(g₁+b₁)-(g₂+b₂)| ≤ 4*W := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp opt,abs_le.mp b,abs_le.mp f]

theorem stopping (u : ℕ → ℝ) {B W : ℝ} (hb : 0 ≤ B) (hw : 0 ≤ W)
    (h : ∀ t, u t ≤ 2*W)
    (hstop : ∀ t, B ≤ ∑ i ∈ range t, u i → u t ≤ 0) (T : ℕ) :
    ∑ i ∈ range T, u i ≤ B+2*W := by
  induction T with
  | zero => simp; positivity
  | succ t ih => rw [sum_range_succ];exact price_stop ih (h t) (hstop t)

theorem potentialA2 {E : Type*} [Fintype E] (β z d : E → ℝ) (lim : ℝ)
    (hpos : ∀ e, 0 < β e) (hβ : ∑ e, β e = 1) (hz : ∑ e, β e * z e = 0)
    (hd : ∀ e, d e ≤ lim) [Nonempty E] :
    log (∑ e, β e * exp (z e + d e)) ≤
      lim + log (1 + ∑ e, β e * (exp (z e) - 1 - z e)) := by
  have hh : 0 < ∑ e, β e * exp (z e + d e) :=
    sum_pos (fun e _ => mul_pos (hpos e) (exp_pos _)) univ_nonempty
  have he : 1 + ∑ e, β e * (exp (z e) - 1 - z e) = ∑ e, β e * exp (z e) := by
    simp only [mul_sub, mul_one,sum_sub_distrib,hβ,hz];ring
  rw [he,← log_exp lim,← log_mul (exp_pos _).ne'
    (sum_pos (fun e _ => mul_pos (hpos e) (exp_pos (z e))) univ_nonempty).ne']
  apply log_le_log hh
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [exp_add, mul_comm (exp lim), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hd e)) (mul_pos (hpos e) (exp_pos _)).le

end Part2.JointECND
