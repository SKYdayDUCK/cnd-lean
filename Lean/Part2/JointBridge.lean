import Part2.JointGeometry
noncomputable section
open Finset Real
namespace Part2.JointECND
set_option maxHeartbeats 3400000
namespace Bank
variable {E K : Type*} [Fintype E] {b : Bank E K} {T : ℕ} {W : ℝ}

/-- Construction of the regularity witness from the actual clipped budget,
    dormant rule, normalized excess identity and paper's two learning-rate limits.
    Lower and upper rate assumptions are written without division. -/
theorem regular_of_update
    (hT : 1 ≤ T) (hW : 0 < W)
    (prior : b.total 0 = 1)
    (lo : ∀ e, 1 ≤ b.eta e * (2*(4*W*sqrt T)))
    (hi : ∀ e, b.eta e * (4*W*sqrt T) ≤ 1)
    (small : ∀ t, b.charge t ≤ 2*W)
    (off : ∀ t, W*sqrt T ≤ ∑ i ∈ range t, b.charge i → b.charge t ≤ 0)
    (nonneg : ∀ t, 0 ≤ b.charge t)
    (comp : ∀ t, b.common t ≤ b.charge t)
    (dormant : ∀ t < T, ∀ e, ¬b.active t e → b.weight (t+1) e = b.weight t e)
    (span : ∀ t < T, ∀ e, b.active t e → |b.score t (b.arm e)| ≤ 4*W)
    (balance : ∀ t < T, ∑ e, b.weight t e *
       (@ite ℝ (b.active t e) (Classical.propDecidable _) (b.eta e * b.score t (b.arm e)) 0) = 0) :
    b.Regular T (4*W*sqrt T) := by
  classical
  have htr : (1:ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : 0 < (T:ℝ) := by linarith
  have hsq : 1 ≤ sqrt T := by simpa using Real.sqrt_le_sqrt htr
  have hu : 0 < 4*W*sqrt T := by positivity
  refine ⟨hu,prior,lo,?_,?_⟩
  · intro n _
    exact (stopping b.charge (by positivity) hW.le small off n).trans
      (by nlinarith)
  intro t ht
  let z := fun e => if b.active t e then b.eta e * b.score t (b.arm e) else 0
  let d := fun e => if b.active t e then b.eta e * b.common t else 0
  have hz (e : E) : |z e| * sqrt T ≤ 1 := by
    by_cases he : b.active t e
    · simp only [z,if_pos he,abs_mul,abs_of_pos (b.pos e)]
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (span t ht e he) (b.pos e).le) (sqrt_nonneg T)
      rw [mul_assoc (b.eta e) (4*W)] at hh
      exact hh.trans (hi e)
    · simp [z,he]
  refine ⟨z,d,?_,balance t ht,?_,?_,?_⟩
  · intro e
    by_cases he : b.active t e
    · simp only [z,d,if_pos he,b.update t e he,mul_add]
    · simp [z,d,he,dormant t ht e he]
  · intro e; nlinarith [hz e,abs_nonneg (z e)]
  · intro e
    apply (le_div_iff₀ ht0).mpr
    have hp : (|z e| * sqrt T)^2 ≤ 1 := pow_le_one₀ (by positivity) (hz e)
    rwa [mul_pow,sq_abs,sq_sqrt ht0.le] at hp
  · intro e
    by_cases he : b.active t e
    · simp only [d,if_pos he]
      apply (le_div_iff₀ hu).mpr
      calc
        _ ≤ b.eta e * b.charge t * (4*W*sqrt T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (comp t) (b.pos e).le) hu.le
        _ = b.eta e * (4*W*sqrt T) * b.charge t := by ring
        _ ≤ b.charge t := mul_le_of_le_one_left (nonneg t) (hi e)
    · simp only [d,if_neg he]
      exact div_nonneg (nonneg t) hu.le

end Bank

theorem correction_cap {K : Type*} [Fintype K] (p q l : K → ℝ) (M : K → K → ℝ)
    {u κ : ℝ} (hu : 0 ≤ u) (hk : κ ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ stdSimplex ℝ K)
    (consistent : ∀ j, ∑ i, q i * M i j = p j)
    (bound : ∀ i, (∑ j, M i j * l j) - l i ≤ u) :
    κ * (∑ i, (p i-q i)*l i) ≤ u := by
  have h := transport univ q (fun i => (∑ j, M i j * l j) - l i) u
    (fun i _ => hq.1 i) hq.2 (fun i _ => bound i)
  simp only [mul_sub,sum_sub_distrib,mul_sum,← mul_assoc] at h
  rw [sum_comm] at h
  simp only [← sum_mul,consistent] at h
  simp only [sub_mul,sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left h hk.1).trans (mul_le_of_le_one_left hu hk.2)

open QRegret

/-- Balance of the expert excess follows from the proposal identity
    (unnormalized form of (17)) and transport, also for unequal rates. -/
theorem center_from_mixture {E K : Type*} [Fintype E] [Fintype K] [DecidableEq K]
    (arm : E → K) (z : E → ℝ) (q p l : K → ℝ) (M : K → K → ℝ)
    (mix : ∀ i, (∑ e, z e * (if arm e = i then 1 else 0)) = (∑ e, z e)*q i)
    (consistent : ∀ j, ∑ i, q i * M i j = p j) :
    ∑ e, z e * (score p l - score (M (arm e)) l) = 0 := by
  have he (j : K) : ∑ e, z e * M (arm e) j = (∑ e, z e)*p j := by
    calc
      _ = ∑ e, ∑ i, z e * (if arm e = i then (1:ℝ) else 0) * M i j := by
        simp [mul_ite,ite_mul]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← sum_mul, mix, mul_assoc, ← mul_sum, consistent]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  unfold score
  have hm : ∑ e, z e * ∑ j, M (arm e) j * l j = (∑ e,z e) * ∑ j,p j*l j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp_rw [← mul_assoc,← sum_mul,he]
  exact sub_eq_zero.mpr hm.symm

theorem mean_span {K : Type*} [Fintype K] (p r l : K → ℝ) {D : ℝ}
    (hp : p ∈ stdSimplex ℝ K) (hr : r ∈ stdSimplex ℝ K)
    (support : ∀ i, 0 < r i → 0 < p i)
    (hs : ∀ i j, 0 < p i → 0 < p j → |l i-l j| ≤ D) :
    |score p l - score r l| ≤ D := by
  have avg (u v : K → ℝ) (hu : u ∈ stdSimplex ℝ K) (hv : v ∈ stdSimplex ℝ K)
      (hu' : ∀ i, 0 < u i → 0 < p i) (hv' : ∀ i, 0 < v i → 0 < p i) :
      score u l ≤ score v l + D := by
    calc
      _ ≤ ∑ i, u i * (score v l + D) := by
        apply sum_le_sum
        intro i _
        rcases (hu.1 i).eq_or_lt with hi|hi
        · rw [← hi];simp
        apply mul_le_mul_of_nonneg_left _ hi.le
        have h : ∑ j, v j*l i ≤ ∑ j, v j*(l j+D) := by
          apply sum_le_sum
          intro j _
          rcases (hv.1 j).eq_or_lt with hj|hj
          · rw [← hj];simp
          exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp
            (hs i j (hu' i hi) (hv' j hj))).2]) hj.le
        simp only [mul_add,sum_add_distrib,← sum_mul,hv.2,one_mul] at h
        exact h
      _ = _ := by rw [← sum_mul,hu.2,one_mul]
  rw [abs_le]
  constructor <;> linarith [avg p r hp hr (fun _ h => h) support,
    avg r p hr hp support (fun _ h => h)]

def actualCharge {K : Type*} [Fintype K] [Nonempty K] (M : K → K → ℝ) (l : K → ℝ) :=
  univ.sup' univ_nonempty (fun k => max (score (M k) l - l k) 0)

theorem price_bounds {K : Type*} [Fintype K] [Nonempty K] (M : K → K → ℝ)
    (l : K → ℝ) {D : ℝ} (hd : 0 ≤ D) (hm : ∀ k, score (M k) l - l k ≤ D) :
    (∀ k, score (M k) l - l k ≤ actualCharge M l) ∧
    0 ≤ actualCharge M l ∧ actualCharge M l ≤ D := by
  have h (k : K) : max (score (M k) l - l k) 0 ≤ actualCharge M l :=
    le_sup' (fun i => max (score (M i) l - l i) 0) (mem_univ k)
  obtain ⟨k⟩ := ‹Nonempty K›
  exact ⟨fun i => (le_max_left _ _).trans (h i), (le_max_right _ _).trans (h k),
    sup'_le _ _ (fun i _ => max_le (hm i) hd)⟩

theorem zero_width {K : Type*} [Fintype K] (p l : K → ℝ)
    (hp : p ∈ stdSimplex ℝ K) (opt : ∀ i j, 0 < p i → l i ≤ l j) (k : K) :
    score p l - l k ≤ 0 := by
  rw [sub_nonpos]
  calc
    _ ≤ ∑ j, p j*l k := by
      apply sum_le_sum
      intro i _
      rcases (hp.1 i).eq_or_lt with hi|hi
      · rw [← hi]
        simp
      exact mul_le_mul_of_nonneg_left (opt i k hi) hi.le
    _ = _ := by rw [← sum_mul,hp.2,one_mul]

theorem singleton {K : Type*} [Fintype K] [Subsingleton K] (p l : K → ℝ)
    (hp : p ∈ stdSimplex ℝ K) (k : K) : score p l - l k = 0 := by
  have h : score p l = ∑ j,p j*l k := sum_congr rfl (fun j _ => by rw [Subsingleton.elim j k])
  rw [h,← sum_mul,hp.2,one_mul,sub_self]

end Part2.JointECND
