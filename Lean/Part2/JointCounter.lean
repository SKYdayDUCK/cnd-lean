import Part2.JointProof
noncomputable section
open Finset Real MeasureTheory Filter
namespace Part2.JointECND.Counter
set_option maxHeartbeats 3000000
/- Each component sums normalized weights over all starting times. Every start
   has exactly T-t possible end times; the common multiplicity and the prior
   cancel in the proposal. The new start contributes one unit to each component. -/
structure State where
  a : ℝ
  b : ℝ
  c : ℝ
def mass (w : State) := w.a + w.b + w.c
def q₂ (w : State) := w.b / mass w
def q₃ (w : State) := w.c / mass w
def drift (w : State) := q₂ w/4 - q₃ w
def first : State := ⟨1,1,1⟩
def step (η : ℝ) (n : ℕ) (w : State) : State :=
  let d := if n = 0 then (5/12:ℝ) else drift w
  ⟨1+w.a*exp (η*d), 1+w.b*exp (η*(d-1/4)),
     1+w.c*exp (η*(d-(if n = 0 then 1 else 0)))⟩
def run (η : ℝ) : ℕ → State
  | 0 => first
  | n+1 => step η n (run η n)

def objective (x y z a b c : ℝ) := y/2 + 2*z + (|x-a|+|y-b|+|z-c|)/2
theorem optimizer {a b c x y z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hs : a+b+c=x+y+z) :
    objective (a+c) b 0 a b c ≤ objective x y z a b c := by
  unfold objective
  rw [add_sub_cancel_left,sub_self,abs_zero,zero_sub,abs_neg,abs_of_nonneg hc]
  linarith [le_abs_self (x-a),abs_nonneg (y-b),neg_le_abs (z-c)]

def Good (w : State) := 0 < w.a ∧ 0 < w.b ∧ 0 < w.c ∧ w.a ≤ 2*w.c ∧ w.b ≤ 2*w.c

theorem drift_bounds {w : State} (h : Good w) : -1 ≤ drift w ∧ drift w ≤ -(1/10:ℝ) := by
  obtain ⟨a,b,c,h₁,h₂⟩ := h
  have hp : 0 < mass w := by unfold mass;linarith
  have eq : drift w = (w.b/4-w.c) / mass w := by
    unfold drift q₂ q₃
    rw [sub_div,div_right_comm]
  rw [eq,le_div_iff₀ hp,div_le_iff₀ hp]
  unfold mass
  constructor <;> linarith

variable {η : ℝ}
theorem good (hη : 0 < η) (he : η ≤ 1/4) (n : ℕ) : Good (run η n) := by
  induction n with
  | zero => norm_num [Good,run,first]
  | succ n ih =>
    rcases ih with ⟨a,b,c,h₁,h₂⟩
    rw [run]
    unfold Good step
    dsimp only
    refine ⟨by positivity,by positivity,by positivity,?_,?_⟩
    · by_cases hn : n=0
      · have hy : exp (η*(5/12)) ≤ 2*exp (η*(5/12-1)) := by
          have hz := add_one_le_exp (-η)
          have hm := mul_le_mul_of_nonneg_left (show 1 ≤ 2*exp (-η) by linarith)
            (exp_pos (η*(5/12))).le
          rw [mul_one,mul_left_comm,← exp_add] at hm
          convert hm using 2
          ring_nf
        simp only [hn,run,first,if_true,one_mul]
        linarith
      · simp only [if_neg hn,sub_zero]
        linarith [mul_le_mul_of_nonneg_right h₁ (exp_pos (η*drift (run η n))).le]
    · by_cases hn : n=0
      · have hy : exp (η*(5/12-1/4)) ≤ 2*exp (η*(5/12-1)) := by
          have hz := add_one_le_exp (η*(-3/4))
          have hm := mul_le_mul_of_nonneg_left (show 1 ≤ 2*exp (η*(-3/4)) by linarith)
            (exp_pos (η*(5/12-1/4))).le
          rw [mul_one,mul_left_comm,← exp_add] at hm
          convert hm using 2
          ring_nf
        simp only [hn,run,first,if_true,one_mul]
        linarith
      · simp only [if_neg hn,sub_zero]
        have hh := mul_le_mul h₂ (show exp (η*(drift (run η n)-1/4)) ≤
          exp (η*drift (run η n)) by rw [exp_le_exp];linarith)
          (exp_pos _).le (by positivity)
        linarith

def G (r : ℝ) (n : ℕ) := ∑ i ∈ range n, r^i
theorem Gsucc (r : ℝ) (n : ℕ) : G r (n+1) = 1 + G r n*r := by
  unfold G
  rw [sum_range_succ',sum_mul]
  simp [pow_succ,add_comm]

theorem geo {r : ℝ} (h : 0 ≤ r) (hl : r ≤ 1) (n : ℕ) :
    G r n ≤ 20*G (r^20) n := by
  have h₀ : G r n ≤ G r (20*n) := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ 20*n))
      (fun _ _ _ => by positivity)
  refine h₀.trans ?_
  clear h₀
  unfold G
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,sum_range_succ _ n,mul_add]
    apply add_le_add ih
    simp_rw [pow_add, ← pow_mul]
    rw [← mul_sum,mul_comm (20:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs := sum_le_sum (s:=range 20) (f:=fun i => r^i) (g:=fun _ => (1:ℝ))
      (fun i _ => pow_le_one₀ h hl)
    simpa using hs

def decay (η : ℝ) := exp (-η/10)
theorem upper (hη : 0 < η) (he : η ≤ 1/4) (n : ℕ) :
    let w := run η n
    let H := exp 1 * G (decay η) (n+1)
    w.a ≤ H ∧ w.b ≤ H ∧ w.c ≤ H := by
  have h₀ : 1 ≤ exp 1 := by linarith [add_one_le_exp 1]
  induction n with
  | zero => simp [run,first,G,h₀]
  | succ n ih =>
    dsimp only at *
    rw [run,Gsucc _ (n+1),mul_add,mul_one,← mul_assoc]
    have h := good hη he n
    have hd := (drift_bounds h).2
    rcases h with ⟨ha,hb,hc,_,_⟩
    unfold step
    dsimp only
    by_cases hn : n=0
    · simp only [hn,run,first,if_true,one_mul, G, zero_add,sum_range_one,pow_zero,mul_one,
        decay,← exp_add]
      refine ⟨add_le_add h₀ ?_,add_le_add h₀ ?_,add_le_add h₀ ?_⟩ <;>
        rw [exp_le_exp] <;> linarith
    · simp only [if_neg hn,sub_zero]
      have f (x y : ℝ) (hp : 0 ≤ x) (hh : x ≤ exp 1 * G (decay η) (n+1))
          (hy : y ≤ -(1/10 : ℝ)) :
          1+x*exp (η*y) ≤ exp 1+exp 1*G (decay η) (n+1)*decay η := by
        apply add_le_add h₀
        exact mul_le_mul hh (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (hp.trans hh)
      exact ⟨f _ _ ha.le ih.1 hd, f _ _ hb.le ih.2.1 (by linarith),f _ _ hc.le ih.2.2 hd⟩

theorem lower (hη : 0 < η) (he : η ≤ 1/4) (n : ℕ) :
    G (decay η ^ 20) (n+1) ≤ (run η n).b := by
  induction n with
  | zero => simp [G,run,first]
  | succ n ih =>
    have h := good hη he n
    have hd := (drift_bounds h).1
    rw [run,Gsucc _ (n+1)]
    unfold step
    dsimp only
    apply add_le_add le_rfl
    apply mul_le_mul ih _ (pow_nonneg (exp_pos _).le _) h.2.1.le
    rw [← exp_nat_mul, exp_le_exp]
    norm_num
    split <;> nlinarith

theorem G1 (hη : 0 < η) (he : η ≤ 1/4) (n : ℕ) :
    1/(240*exp 1) ≤ q₂ (run η n) / 4 := by
  have h := good hη he n
  have hl := lower hη he n
  rcases upper hη he n with ⟨ha,hb,hc⟩
  have hg := geo (r:=decay η) (exp_pos _).le (exp_le_one_iff.mpr (by linarith)) (n+1)
  apply counter_bound hg _ hl
  · rcases h with ⟨hu,hv,hw,_,_⟩;unfold mass;linarith
  · unfold mass;linarith

theorem pseudo_lower (hη : 0 < η) (he : η ≤ 1/4) (T : ℕ) :
    (T:ℝ)/(240*exp 1) ≤ ∑ t ∈ range T, q₂ (run η t) / 4 := by
  have hh := sum_le_sum (s:=range T) (fun t _ => G1 hη he t)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  exact le_trans (by ring_nf; exact le_rfl) hh
open CNDPayment
/-- The three costs only need to be in [0,1] with the second cost at least
    1/4. Server 2 has the unchanged probability q₂ throughout the run. -/
theorem realized_lower {Ω ι : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {θ : ι → ℝ} {R M D : ℝ} (m : CNDProbability.M1Model ℱ μ θ R M D)
    (cost : ι → ℝ) (j : ι) (hc : ∀ k, cost k ∈ Set.Icc (0:ℝ) 1)
    (hj : 1/4 ≤ cost j) (hη : 0 < η) (he : η ≤ 1/4) (T : ℕ)
    (hp : ∀ t < T, ∀ ω, m.p t j ω = q₂ (run η t)) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) :
    μ.real {ω | (∑ t ∈ range T, cost (m.action t ω)) <
      (T:ℝ)/(240*exp 1) - (1/2)*sqrt (2*T*log (1/δ))} ≤ δ := by
  let l := fun (_:ℕ) (i:ι) (_:Ω) => -cost i
  have hl := public_interval_tail m l (show (0:ℝ) ≤ 1/2 by norm_num)
    (fun _ _ => measurable_const)
    (by intro n ω i k _ _;unfold l;rw [abs_le];constructor <;>
        linarith [(hc i).1,(hc i).2,(hc k).1,(hc k).2])
    0 T (failure_log_pos le_rfl hd hd')
  rw [exp_neg,exp_log (by positivity),one_div δ,inv_inv] at hl
  refine le_trans (measureReal_mono ?_) hl
  intro ω hω
  have hsum := sum_le_sum (s := range T) (fun t ht =>
    show q₂ (run η t)/4 ≤ ∑ k, m.p t k ω * cost k from by
      refine le_trans ?_ (single_le_sum (f:=fun k => m.p t k ω * cost k)
        (fun i _ => mul_nonneg (m.p_nonneg t ω i) (hc i).1) (mem_univ j))
      rw [← hp t (mem_range.mp ht) ω]
      nlinarith [mul_le_mul_of_nonneg_left hj (m.p_nonneg t ω j)])
  simp only [Set.mem_setOf_eq,intervalSum,actualPublicResidual,l,zero_add,mul_neg,
    sum_neg_distrib,sum_sub_distrib] at hω ⊢
  rw [one_div δ] at hω
  linarith [pseudo_lower hη he T]

end Part2.JointECND.Counter
