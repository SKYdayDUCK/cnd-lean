import Part2.TrackingPath

noncomputable section
open MeasureTheory Finset
namespace Part2.TrackingLower
variable {N K : ℕ} {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]

/-- One distinguished server and K-1 identical alternatives. -/
def price (j : Fin K) (B r : ℝ) (i : Fin K) :=
  if i = j then B*(1+r)/2 else B*(1-r)/2

theorem average_price (j : Fin K) (B r : ℝ) (p : Fin K → ℝ) (h : ∑ i, p i = 1) :
    ∑ i, p i * price j B r i = paid B (2*p j-1) r := by
  have he (i : Fin K) : p i * price j B r i =
      p i * (B*(1-r)/2) + if i=j then p j * (B*r) else 0 := by
    by_cases hi : i=j <;> simp [price,hi]
    ring
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,h]
  simp [paid]
  ring

def choose (j k : Fin K) (v : ℝ) := if v = 1 then j else k

theorem witness_price (j k : Fin K) (hne : k ≠ j) (B r z : ℝ) :
    price j B r (choose j k (best z)) = paid B (best z) r := by
  rcases best_is_arm z with h|h <;> rw [h] <;> norm_num [choose,price,paid,hne]

def legal (s : ℕ) (a : ℕ → Fin K) (N : ℕ) :=
  ((range (N-1)).filter (fun t => a (t+1) ≠ a t)).card ≤ s

def regret (s : ℕ) (B : ℝ) (j : Fin K) (p : Seed → ℕ → World N → Fin K → ℝ)
    (w : World N) (a : ℕ → Fin K) (u : Seed) :=
  ∑ t ∈ range N, if t < (s+1)*(N/(s+1)) then
    (∑ i, p u t w i * price j B (sign t w) i) - price j B (sign t w) (a t) else 0

/-- The fixed environment and the comparison path are chosen independently of the seed.
A witness path lower-bounds the maximum over all paths satisfying the switch budget. -/
theorem policy_lower_bound (j k : Fin K) (hne : k ≠ j)
    (p : Seed → ℕ → World N → Fin K → ℝ)
    (hp : ∀ u t w i, 0 ≤ p u t w i) (h1 : ∀ u t w, ∑ i, p u t w i = 1)
    (hc : ∀ u, causal (fun t w => 2*p u t w j-1))
    (hm : ∀ t w, Measurable (fun u => p u t w j))
    (s : ℕ) (hs : s < N) (B : ℝ) (hB : 0 < B) :
    let a := B/(2*Real.sqrt 6)*Real.sqrt ((N:ℝ)*(s+1:ℕ))
    (∃ w path, legal s path N ∧ (1:ℝ)/48 ≤ μ.real {u | a/2 ≤ regret s B j p w path u}) ∧
    (∃ w path, legal s path N ∧ a ≤ ∫ u, regret s B j p w path u ∂μ) := by
  intro a
  let m := N/(s+1)
  let x := fun (u : Seed) (t : ℕ) (w : World N) => 2*p u t w j-1
  have hx (u t w) : |x u t w| ≤ 1 := by
    have hj := single_le_sum (f:=p u t w) (fun i _ => hp u t w i) (mem_univ j)
    rw [h1] at hj
    unfold x
    rw [abs_le]
    constructor <;> linarith [hp u t w j]
  have hmeas (t w) : Measurable (fun u => x u t w) :=
    (measurable_const.mul (hm t w)).sub measurable_const
  let path := fun (w : World N) (t : ℕ) => choose j k (comparator s m w t)
  have hleg (w : World N) : legal s (path w) N := by
    refine le_trans (card_le_card ?_) (switch_budget s m w)
    intro t ht
    obtain ⟨hmem,hne'⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hmem,fun h => hne' (congrArg (choose j k) h)⟩
  have heq (w : World N) : regret s B j p w (path w) = fun u => gap B (s+1) m (x u) w := by
    funext u
    rw [gap_on_path s m (Nat.mul_div_le N (s+1))]
    unfold regret
    apply sum_congr rfl
    intro t _
    rw [average_price j B _ _ (h1 u t w)]
    simp only [path,comparator,witness_price j k hne,m,x]
  obtain ⟨⟨w,hw⟩,⟨v,hv⟩⟩ := randomized_lower_bound μ x hc hx hmeas s hs B hB
  constructor
  · refine ⟨w,path w,hleg w,?_⟩
    rw [heq]
    exact hw
  · refine ⟨v,path v,hleg v,?_⟩
    rw [heq]
    exact hv

end Part2.TrackingLower
