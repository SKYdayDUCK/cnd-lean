import Part2.ExponentialCorrection
import SwitchingRuns
import staging.cnd20261024.payment.FiniteHoeffding
import staging.cnd20261024.payment.IntervalAzuma

/-! Appendix M.1. Zero-based time, closed windows, and two arms.
With no private costs and exact broadcast, the decision is the expert mixture.
All rates are fixed per window and shared by its two arms. -/

noncomputable section
namespace Part2.ExponentialBlocks
open Finset MeasureTheory Filter
open scoped ProbabilityTheory BigOperators

def optimal (n t : ℕ) : Bool := decide (t / n % 2 = 1)

def cost (n t : ℕ) (k : Bool) : ℝ := if k = optimal n t then 0 else 1

def saw (n t : ℕ) : ℕ := if t / n % 2 = 0 then t % n else n - t % n

variable {n : ℕ}

theorem block_timing (hn : 0 < n) (b i : ℕ) (hi : i < n) :
    optimal n (b*n+i) = decide (b % 2 = 1) := by
  simp only [optimal, Nat.add_comm (b*n), Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt hi, zero_add]

private theorem advance (hn : 0 < n) (t : ℕ) :
    ((t+1)/n = t/n ∧ (t+1)%n = t%n+1) ∨
    ((t+1)/n = t/n+1 ∧ (t+1)%n = 0 ∧ t%n+1 = n) := by
  have eq : t+1 = t%n+1 + (t/n)*n := by
    have h := Nat.mod_add_div t n
    rw [Nat.mul_comm n] at h
    omega
  have hm := Nat.mod_lt t hn
  by_cases h : t%n + 1 < n
  · left
    conv_lhs => rw [eq, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h, zero_add]
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
    exact ⟨rfl,rfl⟩
  · have h' : t%n + 1 = n := by omega
    right
    rw [eq, h', Nat.add_mul_div_right _ _ hn, Nat.div_self hn, Nat.add_mul_mod_self_right,
      Nat.mod_self]
    omega

theorem switch_index (hn : 0 < n) (t : ℕ) :
    SwitchingRuns.runIndex (optimal n) t = t/n := by
  induction t with
  | zero => simp [SwitchingRuns.runIndex]
  | succ t ih =>
    rw [SwitchingRuns.runIndex, ih]
    rcases advance hn t with h | h
    · simp [optimal,h.1]
    · have he : optimal n (t+1) ≠ optimal n t := by
        simp [optimal,h.1]; omega
      rw [if_neg he, h.1]

theorem exact_switches (hn : 2 ≤ n) :
    ((range (n*n-1)).filter (fun t => optimal n (t+1) ≠ optimal n t)).card = n-1 := by
  have hp : 0 < n := by omega
  rw [← SwitchingRuns.runIndex_eq_actual_changes, switch_index hp]
  have h : n*n-1 = n-1 + (n-1)*n := by
    rw [Nat.sub_mul, one_mul]
    have hp' := Nat.mul_le_mul_right n (show 1 ≤ n by omega)
    omega
  rw [h, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega : n-1<n),zero_add]

theorem tracking_scale (hn : 2 ≤ n) :
    Real.sqrt (((n*n:ℕ):ℝ) * ((((range (n*n-1)).filter
      (fun t => optimal n (t+1) ≠ optimal n t)).card + 1:ℕ) : ℝ)) =
      ((n*n:ℕ):ℝ) ^ (3/4 : ℝ) := by
  rw [exact_switches hn, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  push_cast
  rw [Real.sqrt_eq_rpow, show (n:ℝ)*n*n = (n:ℝ)^3 by ring,
    show (n:ℝ)*n = (n:ℝ)^2 by ring,
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ))]
  norm_num

theorem saw_step (hn : 0 < n) (t : ℕ) :
    (saw n (t+1) : ℝ) = saw n t + (cost n t true - cost n t false) := by
  have hm := Nat.mod_lt t hn
  rcases advance hn t with h | h
  · have h' := Nat.mod_lt (t+1) hn
    rw [h.2] at h'
    by_cases hh : t/n%2 = 0
    · simp [saw,h.1,h.2,hh,cost,optimal]
    · have hh' : t/n%2 = 1 := by omega
      simp [saw,h.1,h.2,hh',cost,optimal,Nat.cast_sub (by omega : t%n+1 ≤ n),
        Nat.cast_sub hm.le]
      ring
  · by_cases hh : t/n%2 = 0
    · have hp : (t+1)/n%2 = 1 := by omega
      have hcast : (t%n:ℕ) + (1:ℝ) = n := by exact_mod_cast h.2.2
      simp [saw,hp,h.2.1,hh,cost,optimal,hcast]
    · have hp : (t+1)/n%2 = 0 := by omega
      have hh' : t/n%2 = 1 := by omega
      have hh'' : n - t%n = 1 := by omega
      simp [saw,hp,h.2.1,hh',hh'',cost,optimal]

theorem saw_prefix (hn : 0 < n) (t : ℕ) :
    ∑ i ∈ range t, (cost n i true - cost n i false) = (saw n t : ℝ) := by
  induction t with
  | zero => simp [saw]
  | succ t ih => rw [sum_range_succ, ih, saw_step hn]

theorem saw_bound (hn : 0 < n) (t : ℕ) : (saw n t : ℝ) ≤ n := by
  have h := Nat.mod_lt t hn
  exact_mod_cast (show saw n t ≤ n from by unfold saw; split <;> omega)

/-- A pair of experts for each nonempty closed interval in [0,n²). -/
abbrev Window (n : ℕ) := { j : Fin (n*n) × Fin (n*n) // j.1.val ≤ j.2.val }

abbrev awake (j : Window n) (t : ℕ) := t ∈ Icc j.val.1.val j.val.2.val

theorem one_piece (u v : ℕ) (huv : u ≤ v) (hv : v < n*n) :
    ∃ j : Window n, j.val.1.val = u ∧ j.val.2.val = v ∧
      ∀ t, awake j t ↔ u ≤ t ∧ t ≤ v :=
  ⟨⟨(⟨u,by omega⟩,⟨v,hv⟩),huv⟩,rfl,rfl,fun _ => mem_Icc⟩

theorem expert_count_le (n : ℕ) :
    Fintype.card (Window n × Bool) ≤ n*n*(n*n)*2 := by
  rw [Fintype.card_prod,Fintype.card_bool]
  apply Nat.mul_le_mul_right
  exact (Fintype.card_subtype_le _).trans (by simp)

private theorem window_nonempty (hn : 0 < n) : Nonempty (Window n) := by
  obtain ⟨j,_⟩ := one_piece 0 0 le_rfl (Nat.mul_pos hn hn)
  exact ⟨j⟩

def rates (η : Window n → ℝ) : Prop :=
  ∀ j, 1 / (4 * (n:ℝ)) ≤ η j ∧ η j ≤ 1 / (2 * (n:ℝ))

theorem admissible (hn : 0 < n) : rates (n:=n) (fun _ => 1 / (2 * (n:ℝ))) := by
  intro _
  refine ⟨one_div_le_one_div_of_le (by positivity) ?_,le_rfl⟩
  linarith [Nat.cast_pos (α:=ℝ) |>.mpr hn]

def stake (η : Window n → ℝ) (t : ℕ) (w : Window n → Bool → ℝ) (k : Bool)
    (j : Window n) : ℝ := if awake j t then η j * w j k else 0

def mixture (η : Window n → ℝ) (t : ℕ) (w : Window n → Bool → ℝ) (k : Bool) : ℝ :=
  (∑ j, stake η t w k j) / ∑ j, (stake η t w false j + stake η t w true j)

def played (η : Window n → ℝ) (t : ℕ) (w : Window n → Bool → ℝ) : ℝ :=
  ∑ k, mixture η t w k * cost n t k

/-- The uncorrected recursion, keeping inactive weights unchanged. -/
def weights (η : Window n → ℝ) : ℕ → Window n → Bool → ℝ
  | 0 => fun _ _ => 1 / (Fintype.card (Window n × Bool) : ℝ)
  | t+1 => fun j k => if awake j t then
      weights η t j k * Real.exp (η j * (played η t (weights η t) - cost n t k))
    else weights η t j k

def q (η : Window n → ℝ) (t : ℕ) := mixture η t (weights η t)

def active (n t : ℕ) : Finset (Window n × Bool) :=
  univ.filter fun j => awake j.1 t

def advice (j : Window n × Bool) (k : Bool) : ℝ := if j.2 = k then 1 else 0

theorem mixture_original (η : Window n → ℝ) (t : ℕ) (w : Window n → Bool → ℝ) (k : Bool) :
    mixture η t w k = Part2.Prod.mixture (active n t) (fun j => η j.1)
      (fun j => w j.1 j.2) advice k := by
  unfold mixture Part2.Prod.mixture
  congr 1
  · rw [active,sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    cases k <;> by_cases h : awake j t <;>
      simp [Part2.Prod.coefficient,advice,stake,h]
  · rw [active,sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    by_cases h : awake j t <;> simp [Part2.Prod.coefficient,stake,add_comm,h]

theorem update_original (η : Window n → ℝ) (t : ℕ) (j : Window n × Bool) :
    weights η (t+1) j.1 j.2 = weights η t j.1 j.2 * Real.exp
      (η j.1 * Part2.Prod.excess (active n t) (fun i => η i.1)
        (fun i => weights η t i.1 i.2) advice (cost n t) j) := by
  have hl : Part2.Prod.adviceLoss advice (cost n t) j = cost n t j.2 := by
    rcases j with ⟨j,k⟩
    cases k <;> simp [Part2.Prod.adviceLoss,advice]
  have he : played η t (weights η t) = Part2.Prod.mixtureLoss (active n t)
      (fun i => η i.1) (fun i => weights η t i.1 i.2) advice (cost n t) := by
    simp only [played,mixture_original,Part2.Prod.mixtureLoss]
  have ha : j ∈ active n t ↔ awake j.1 t := by simp [active]
  by_cases h : awake j.1 t <;>
    simp [weights,Part2.Prod.excess,ha,h,he,hl]

theorem uniform_prior (hn : 0 < n) (η : Window n → ℝ) :
    (∑ j : Window n × Bool, weights η 0 j.1 j.2) = 1 := by
  letI := window_nonempty hn
  have hc : 0 < (Fintype.card (Window n × Bool):ℝ) := by positivity
  simp only [weights, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem weight_pos (hn : 0 < n) (η : Window n → ℝ) (t : ℕ) (j : Window n) (k : Bool) :
    0 < weights η t j k := by
  induction t with
  | zero =>
    letI := window_nonempty hn
    rw [weights]
    positivity
  | succ t ih =>
    simp only [weights]
    split
    · exact mul_pos ih (Real.exp_pos _)
    · exact ih

theorem weight_at_birth (η : Window n → ℝ) (t : ℕ) (j : Window n)
    (h : t ≤ j.val.1.val) (k : Bool) :
    weights η t j k = weights η 0 j k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hh : ¬ awake j t := fun ha => by have := (mem_Icc.mp ha).1; omega
    simpa only [weights, if_neg hh] using ih (by omega)

theorem log_ratio (hn : 0 < n) (η : Window n → ℝ) (t : ℕ) (j : Window n)
    (h : awake j t) :
    Real.log (weights η t j false) - Real.log (weights η t j true) =
      η j * ((saw n t:ℝ) - saw n j.val.1.val) := by
  induction t with
  | zero =>
    have he : j.val.1.val = 0 := Nat.eq_zero_of_le_zero (mem_Icc.mp h).1
    simp [weights,he]
  | succ t ih =>
    obtain ⟨hu,hv⟩ := mem_Icc.mp h
    by_cases hh : t+1 = j.val.1.val
    · rw [weight_at_birth _ _ _ hh.le, weight_at_birth _ _ _ hh.le, ← hh]
      simp [weights]
    · have ht : awake j t := mem_Icc.mpr ⟨by omega,by omega⟩
      simp only [weights, if_pos ht]
      rw [Real.log_mul (weight_pos hn η t j false).ne' (Real.exp_pos _).ne',
        Real.log_mul (weight_pos hn η t j true).ne' (Real.exp_pos _).ne',
        Real.log_exp,Real.log_exp,saw_step hn]
      linarith [ih ht]

theorem ratio_identity (hn : 0 < n) (η : Window n → ℝ) (t : ℕ) (j : Window n)
    (h : awake j t) :
    Real.log (weights η t j false / weights η t j true) =
      η j * ∑ i ∈ Ico j.val.1.val t, (cost n i true - cost n i false) := by
  rw [Real.log_div (weight_pos hn η t j false).ne' (weight_pos hn η t j true).ne',
    log_ratio hn _ _ _ h, ← saw_prefix hn t, ← saw_prefix hn j.val.1.val,
    ← sum_range_add_sum_Ico _ (mem_Icc.mp h).1, add_sub_cancel_left]

variable {η : Window n → ℝ}

theorem rate_pos (hn : 0 < n) (hη : rates η) (j : Window n) : 0 < η j :=
  lt_of_lt_of_le (by positivity) (hη j).1

theorem ratio_bound (hn : 0 < n) (hη : rates η) (t : ℕ) (j : Window n)
    (h : awake j t) :
    |Real.log (weights η t j false) - Real.log (weights η t j true)| ≤ 1/2 := by
  have he : |(saw n t:ℝ) - saw n j.val.1.val| ≤ (n:ℝ) := by
    have ha := saw_bound hn t
    have hb := saw_bound hn j.val.1.val
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (saw n t),
      Nat.cast_nonneg (α:=ℝ) (saw n j.val.1.val)]
  rw [log_ratio hn _ _ _ h, abs_mul, abs_of_pos (rate_pos hn hη j)]
  calc
    _ ≤ (1 / (2 * (n:ℝ))) * n :=
      mul_le_mul (hη j).2 he (abs_nonneg _) (by positivity)
    _ = 1/2 := by field_simp

theorem stake_ratio (hn : 0 < n) (hη : rates η) (t : ℕ) (k : Bool) (j : Window n) :
    stake η t (weights η t) k j ≤ Real.exp (1/2) * stake η t (weights η t) (!k) j := by
  by_cases ha : awake j t
  · have hl := abs_le.mp (ratio_bound hn hη t j ha)
    have hd : Real.log (weights η t j k) ≤ 1/2 + Real.log (weights η t j (!k)) := by
      cases k <;> simp only [Bool.not_false,Bool.not_true] <;> linarith
    have hw := Real.exp_le_exp.mpr hd
    rw [Real.exp_add, Real.exp_log (weight_pos hn η t j k),
      Real.exp_log (weight_pos hn η t j (!k))] at hw
    simp only [stake,if_pos ha]
    rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left hw (rate_pos hn hη j).le
  · simp [stake,ha]

theorem stake_nonneg (hn : 0 < n) (hη : rates η) (t : ℕ) (k : Bool) (j : Window n) :
    0 ≤ stake η t (weights η t) k j := by
  unfold stake
  split
  · exact (mul_pos (rate_pos hn hη j) (weight_pos hn η t j k)).le
  · exact le_rfl

theorem denominator_pos (hn : 0 < n) (hη : rates η) (t : ℕ) (ht : t < n*n) :
    0 < ∑ j, (stake η t (weights η t) false j + stake η t (weights η t) true j) := by
  obtain ⟨j,_,_,ha⟩ := one_piece t t le_rfl ht
  refine lt_of_lt_of_le ?_ (single_le_sum
    (f:=fun j => stake η t (weights η t) false j + stake η t (weights η t) true j)
    (fun i _ => add_nonneg (stake_nonneg hn hη t false i) (stake_nonneg hn hη t true i))
    (mem_univ j))
  refine add_pos_of_pos_of_nonneg ?_ (stake_nonneg hn hη t true j)
  rw [stake,if_pos ((ha t).mpr ⟨le_rfl,le_rfl⟩)]
  exact mul_pos (rate_pos hn hη j) (weight_pos hn η t j false)

theorem q_simplex (hn : 0 < n) (hη : rates η) (t : ℕ) (ht : t < n*n) :
    (∀ k, 0 ≤ q η t k) ∧ ∑ k, q η t k = 1 := by
  have hp := denominator_pos hn hη t ht
  constructor
  · exact fun k => div_nonneg (sum_nonneg fun j _ => stake_nonneg hn hη t k j) hp.le
  · rw [Fintype.sum_bool]
    unfold q mixture
    rw [← add_div, add_comm, ← sum_add_distrib]
    exact div_self hp.ne'

def a : ℝ := 1 / (1 + Real.sqrt (Real.exp 1))

theorem a_pos : 0 < a := by unfold a; positivity

theorem comparator_zero (n t : ℕ) : cost n t (optimal n t) = 0 := by simp [cost]

theorem arm_lower (hn : 0 < n) (hη : rates η) (t : ℕ) (ht : t < n*n) (k : Bool) :
    a ≤ q η t k := by
  have hp := denominator_pos hn hη t ht
  unfold a q mixture
  rw [← Real.exp_half]
  cases k
  · have hswap : ∀ j, stake η t (weights η t) false j + stake η t (weights η t) true j =
          stake η t (weights η t) true j + stake η t (weights η t) false j :=
        fun j => add_comm _ _
    simp_rw [hswap] at hp ⊢
    exact ExponentialCorrection.paired_error _ _ hp (stake_ratio hn hη t true)
  · exact ExponentialCorrection.paired_error _ _ hp (stake_ratio hn hη t false)

theorem unit_gap (hn : 0 < n) (hη : rates η) (t : ℕ) (ht : t < n*n) :
    a ≤ (∑ k, q η t k * cost n t k) - cost n t (optimal n t) := by
  have h := arm_lower hn hη t ht (!(optimal n t))
  rw [Fintype.sum_bool]
  cases he : optimal n t <;> simpa [cost,he] using h

theorem pseudo_M1 (hn : 2 ≤ n) (hη : rates η) :
    a * ((n*n:ℕ):ℝ) ≤
      ∑ t ∈ range (n*n), ((∑ k, q η t k * cost n t k) - cost n t (optimal n t)) := by
  have h := sum_le_sum (s:=range (n*n)) fun t ht =>
    unit_gap (by omega : 0<n) hη t (mem_range.mp ht)
  simpa [nsmul_eq_mul,mul_comm] using h

section Sampling

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {action : ℕ → Ω → Bool}

/-- The conditional categorical sampling law, required only before the horizon. -/
def Samples (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (η : Window n → ℝ)
    (action : ℕ → Ω → Bool) : Prop :=
  ∀ t < n*n, Measurable[ℱ (t+1)] (action t) ∧
    ∀ f : Bool → ℝ, μ[fun ω => f (action t ω) | ℱ t] =ᵐ[μ]
      fun _ => ∑ k, q η t k * f k

def residual (η : Window n → ℝ) (t : ℕ) (i : Bool) : ℝ :=
  (∑ k, q η t k * cost n t k) - cost n t i

def noise (η : Window n → ℝ) (action : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) : ℝ :=
  if t < n*n then residual η t (action t ω) else 0

omit [IsProbabilityMeasure μ] in
theorem noise_measurable (hl : Samples μ ℱ η action) (t : ℕ) :
    Measurable[ℱ (t+1)] (noise η action t) := by
  unfold noise
  by_cases ht : t < n*n
  · simp only [if_pos ht]
    exact (measurable_of_countable (residual η t)).comp (hl t ht).1
  · simp only [if_neg ht]
    exact measurable_const

theorem cost_span (n t : ℕ) (i j : Bool) : |cost n t i - cost n t j| ≤ 1 := by
  unfold cost
  split_ifs <;> norm_num

omit m₀ in
theorem noise_bound (hn : 0 < n) (hη : rates η) (t : ℕ) (ω : Ω) :
    |noise η action t ω| ≤ 1 := by
  by_cases ht : t < n*n
  · obtain ⟨hp,hs⟩ := q_simplex hn hη t ht
    have he : noise η action t ω =
        ∑ i, q η t i * (cost n t i - cost n t (action t ω)) := by
      simp only [noise,if_pos ht,residual,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, q η t i * 1 := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (cost_span _ _ _ _) (hp i)
      _ = 1 := by simpa using hs
  · simp [noise,ht]

theorem noise_mgf (hn : 0 < n) (hη : rates η) (hl : Samples μ ℱ η action)
    (t : ℕ) (z : ℝ) :
    μ[fun ω => Real.exp (z * noise η action t ω) | ℱ t] ≤ᵐ[μ]
      fun _ => Real.exp ((1 / 2 : ℝ)^2 * z^2 / 2) := by
  by_cases ht : t < n*n
  · obtain ⟨hp,hs⟩ := q_simplex hn hη t ht
    have hc : ∑ i, q η t i * residual η t i = 0 := by
      simp only [residual,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul,sub_self]
    have hb (i j : Bool) : |residual η t i - residual η t j| ≤ 2*(1/2:ℝ) := by
      unfold residual
      rw [sub_sub_sub_cancel_left]
      norm_num
      exact cost_span _ _ _ _
    have h := CNDPayment.centered_finite_hoeffding _ _ hp hs hc (by norm_num) hb z
    simp only [noise,if_pos ht]
    filter_upwards [(hl t ht).2 (fun i => Real.exp (z * residual η t i))] with ω hω
    exact hω.le.trans h
  · simp only [noise,if_neg ht,mul_zero,Real.exp_zero,condExp_const (ℱ.le t)]
    exact ae_of_all μ fun _ => Real.one_le_exp_iff.mpr (by positivity)

def realized (n : ℕ) (action : ℕ → Ω → Bool) (ω : Ω) : ℝ :=
  ∑ t ∈ range (n*n), (cost n t (action t ω) - cost n t (optimal n t))

theorem realized_M1 (hn : 2 ≤ n) (hη : rates η) (hl : Samples μ ℱ η action)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    1 - δ ≤ μ.real {ω | a * ((n*n:ℕ):ℝ) -
      Real.sqrt (((n*n:ℕ):ℝ) * Real.log (1/δ) / 2) ≤ realized n action ω} := by
  let T := n*n
  let L := Real.log (1/δ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hδ).mpr hδ')
  have htail := CNDPayment.interval_hoeffding (noise_measurable hl)
    (noise_bound (by omega : 0<n) hη) (noise_mgf (by omega : 0<n) hη hl)
    (by norm_num) 0 T hL
  have hs : Real.sqrt ((T:ℝ) * L / 2) = 1/2 * Real.sqrt (2*(T:ℝ)*L) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hx : Real.exp (-L) = δ := by
    simp [L,Real.exp_log hδ]
  rw [hx] at htail
  let B := {ω | 1/2 * Real.sqrt (2*(T:ℝ)*L) < CNDPayment.intervalSum (noise η action) 0 T ω}
  have hm : MeasurableSet B := measurableSet_lt measurable_const
    ((CNDPayment.intervalSum_measurable ℱ _ (noise_measurable hl) 0 T).mono (ℱ.le _) le_rfl)
  have hm' : 1-δ ≤ μ.real Bᶜ := by
    rw [measureReal_compl hm,measureReal_univ_eq_one]
    exact sub_le_sub_left htail _
  refine hm'.trans (measureReal_mono ?_)
  intro ω hω
  have hw : CNDPayment.intervalSum (noise η action) 0 T ω ≤
      1/2 * Real.sqrt (2*(T:ℝ)*L) := not_lt.mp hω
  have he : CNDPayment.intervalSum (noise η action) 0 T ω =
      (∑ t ∈ range (n*n), ((∑ k, q η t k * cost n t k) - cost n t (optimal n t)))
      - realized n action ω := by
    unfold realized CNDPayment.intervalSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i hi
    rw [zero_add,noise,if_pos (mem_range.mp hi),residual]
    ring
  change a * (T:ℝ) - Real.sqrt ((T:ℝ)*L/2) ≤ realized n action ω
  rw [hs]
  rw [he] at hw
  dsimp only [T] at *
  linarith [pseudo_M1 hn hη]

end Sampling

end Part2.ExponentialBlocks
