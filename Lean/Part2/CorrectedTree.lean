import Part2.ExponentialCorrection
import staging.cnd20261024.prod.Original

/-! Dyadic-tree specialization of the corrected exponential rule.
The transport, expert library, capped rates and block tuning lemmas are shared
with CNDProd. Only positivity is needed before applying corrected_budget.
The previous exact mass invariant for linear Prod would be false here. -/
noncomputable section
open Finset
namespace Part2.CNDProd
variable {E K : Type*} [Fintype E] [DecidableEq E] [Fintype K]

def correctedWeightsStep (active : Finset E) (eta weight : E → ℝ)
    (advice : E → K → ℝ) (loss : K → ℝ) (e : E) : ℝ :=
  weight e * ExponentialCorrection.step (eta e * Prod.excess active eta weight advice loss e)

def correctedEvolution (active : ℕ → Finset E) (eta init : E → ℝ)
    (advice : ℕ → E → K → ℝ) (loss : ℕ → K → ℝ) : ℕ → E → ℝ
  | 0 => init
  | t + 1 => correctedWeightsStep (active t) eta (correctedEvolution active eta init advice loss t)
      (advice t) (loss t)

/-- A state-machine implementation with these exact updates is the same
trajectory, rather than a second independently quantified run. -/
theorem correctedEvolution_unique (active : ℕ → Finset E) (eta init : E → ℝ)
    (advice : ℕ → E → K → ℝ) (loss : ℕ → K → ℝ) (w : ℕ → E → ℝ)
    (hzero : w 0 = init)
    (hstep : ∀ t, w (t + 1) = correctedWeightsStep (active t) eta (w t) (advice t) (loss t)) :
    w = correctedEvolution active eta init advice loss := by
  funext t
  induction t with
  | zero => exact hzero
  | succ t ih => rw [hstep, ih]; rfl


theorem correctedEvolution_pos (active : ℕ → Finset E) (eta init : E → ℝ)
    (advice : ℕ → E → K → ℝ) (loss : ℕ → K → ℝ)
    (hp : ∀ e, 0 < init e) (t : ℕ) (e : E) :
    0 < correctedEvolution active eta init advice loss t e := by
  induction t with
  | zero => exact hp e
  | succ t ih => exact mul_pos ih (Real.exp_pos _)

/-- The cumulative specialist guarantee for the explicitly defined recursion. -/
theorem correctedEvolution_regret (T : ℕ) (active : ℕ → Finset E) (eta init : E → ℝ)
    (advice : ℕ → E → K → ℝ) (loss : ℕ → K → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (heta : ∀ e, 0 < eta e) (hcap : ∀ e, eta e * (2 * W) ≤ 1 / 2)
    (hactive : ∀ t < T, (active t).Nonempty)
    (hinit : ∀ e, 0 < init e) (hmass : ∑ e, init e = 1)
    (hpair : ∀ t < T, ∀ i ∈ active t, ∀ j ∈ active t,
      |Part2.Prod.adviceLoss (advice t) (loss t) i - Part2.Prod.adviceLoss (advice t) (loss t) j| ≤ 2 * W)
    (e : E) :
    (∑ t ∈ range T, Part2.Prod.excess (active t) eta
      (correctedEvolution active eta init advice loss t) (advice t) (loss t) e) ≤
      Real.log (1 / init e) / eta e + 4 * eta e * W ^ 2 *
        (((range T).filter (fun t => e ∈ active t)).card : ℝ) := by

  let w := correctedEvolution active eta init advice loss
  let x := fun t => Prod.excess (active t) eta (w t) (advice t) (loss t)
  have hw (t : ℕ) := correctedEvolution_pos active eta init advice loss hinit t
  have hr (t : ℕ) (ht : t < T) (i : E) : |x t i| ≤ 2*W := by
    by_cases hi : i ∈ active t
    · simpa only [x,Prod.excess,if_pos hi] using
        mixture_span _ _ _ _ _ _ (hactive t ht) heta (hw t) (hpair t ht) i hi
    · simp [x,Prod.excess,hi,hW]
  have small (t : ℕ) (ht : t < T) (i : E) : |eta i * x t i| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (heta i)]
    exact (mul_le_mul_of_nonneg_left (hr t ht i) (heta i).le).trans (hcap i)
  have balance (t : ℕ) (ht : t < T) : ∑ i, w t i * (eta i * x t i) = 0 := by
    have hd := Prod.denominator_pos (active t) eta (w t)
      (fun i _ => heta i) (fun i _ => hw t i) (hactive t ht)
    simpa only [x,Prod.coefficient,mul_assoc,mul_left_comm,mul_comm] using
      Prod.weighted_excess_zero (active t) eta (w t) (advice t) (loss t) hd.ne'
  have hp := (ExponentialCorrection.corrected_budget T eta w x hinit hmass
    (fun _ _ _ => rfl) small balance e).2
  have hq : (∑ t ∈ range T, x t e ^ 2) ≤
      4 * W ^ 2 * (((range T).filter (fun t => e ∈ active t)).card : ℝ) := by
    calc
      _ ≤ ∑ t ∈ range T, if e ∈ active t then 4 * W ^ 2 else 0 := by
        refine sum_le_sum fun t ht => ?_
        by_cases he : e ∈ active t
        · rw [if_pos he]
          nlinarith [sq_le_sq.mpr ((hr t (mem_range.mp ht) e).trans (le_abs_self _))]
        · simp [x,Prod.excess,he]
      _ = _ := by rw [← sum_filter]; simp; ring
  change Real.log (init e) + eta e * (∑ t ∈ range T, x t e) -
      eta e ^ 2 * (∑ t ∈ range T, x t e ^ 2) ≤ 0 at hp
  have hη := heta e
  rw [one_div,Real.log_inv]
  apply (mul_le_mul_left hη).mp
  rw [mul_add,mul_div_cancel₀ _ hη.ne']
  change eta e * (∑ t ∈ range T, x t e) ≤ _
  linarith only [hp,mul_le_mul_of_nonneg_left hq (sq_nonneg (eta e))]

def correctedTreeWeights (d K : ℕ) (W : ℝ) (advice : ℕ → TreeExpert d K → Fin K → ℝ)
    (loss : ℕ → Fin K → ℝ) : ℕ → TreeExpert d K → ℝ :=
  correctedEvolution (treeActive d K) (treeRate d K W) (treeInit d K) advice loss

def correctedTreePlayed (d K : ℕ) (W : ℝ) (advice : ℕ → TreeExpert d K → Fin K → ℝ)
    (loss : ℕ → Fin K → ℝ) (t : ℕ) : ℝ :=
  Part2.Prod.mixtureLoss (treeActive d K t) (treeRate d K W)
    (correctedTreeWeights d K W advice loss t) (advice t) (loss t)

/-- Full tree blocks: both long and short branches are proved for the same
prescribed eta and the same actual recursively updated trajectory. -/
theorem correctedTree_block_bound {d K T : ℕ} {W : ℝ} (hK : 2 ≤ K) (hW : 0 < W)
    (hT : T ≤ 2 ^ d) (advice : ℕ → TreeExpert d K → Fin K → ℝ) (loss : ℕ → Fin K → ℝ)
    (hpair : ∀ t < T, ∀ i ∈ treeActive d K t, ∀ j ∈ treeActive d K t,
      |Part2.Prod.adviceLoss (advice t) (loss t) i - Part2.Prod.adviceLoss (advice t) (loss t) j| ≤ 2 * W)
    (J : ℕ × ℕ) (hJ : J ∈ blocks d 0) (hEnd : J.1 + J.2 ≤ T) (k : Fin K) :
    (∑ t ∈ Ico J.1 (J.1 + J.2),
      (correctedTreePlayed d K W advice loss t - Part2.Prod.adviceLoss (advice t) (loss t) (⟨J, hJ⟩, k))) ≤
      (4 * W * Real.sqrt (logExperts d K)) * Real.sqrt (J.2 : ℝ) := by
  let e : TreeExpert d K := (⟨J, hJ⟩, k)
  have hfilter : (range T).filter (fun t => e ∈ treeActive d K t) = Ico J.1 (J.1 + J.2) := by
    ext t
    simp only [mem_filter, mem_range, treeActive, mem_univ, true_and, mem_Ico]
    dsimp [e]
    omega
  have heq : (∑ t ∈ range T, Part2.Prod.excess (treeActive d K t) (treeRate d K W)
      (correctedTreeWeights d K W advice loss t) (advice t) (loss t) e) =
      ∑ t ∈ Ico J.1 (J.1 + J.2), (correctedTreePlayed d K W advice loss t -
        Part2.Prod.adviceLoss (advice t) (loss t) e) := by
    simp_rw [Part2.Prod.excess]
    rw [← sum_filter, hfilter]
    rfl
  have hinit (i : TreeExpert d K) : 0 < treeInit d K i := by
    have hA := logExperts_pos (d := d) hK
    have hN : 0 < (expertCount d K : ℝ) := by
      by_contra hn
      have he : expertCount d K = 0 := by exact_mod_cast (le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _))
      simp [logExperts, he] at hA
    exact one_div_pos.mpr hN
  have hi (t : ℕ) := correctedEvolution_pos (treeActive d K) (treeRate d K W) (treeInit d K)
    advice loss hinit t
  have hspan : ∀ t < T, ∀ i ∈ treeActive d K t,
      |correctedTreePlayed d K W advice loss t - Part2.Prod.adviceLoss (advice t) (loss t) i| ≤ 2 * W := by
    intro t ht i he
    exact mixture_span _ _ _ _ _ _ (tree_active_nonempty hK hT ht)
      (tree_rates_pos hK hW) (hi t) (hpair t ht) i he
  have hm : 0 < (J.2 : ℝ) := by exact_mod_cast (block_bounds hJ).2.1
  have hA : 0 < logExperts d K := logExperts_pos hK
  by_cases hl : 4 * logExperts d K ≤ (J.2 : ℝ)
  · have hp := correctedEvolution_regret T (treeActive d K) (treeRate d K W) (treeInit d K)
      advice loss W hW.le (tree_rates_pos hK hW) (fun _ => rate_cap hW)
      (fun _ ht => tree_active_nonempty hK hT ht)
      hinit (tree_initial_mass d K hK) hpair e
    change (∑ t ∈ range T, Part2.Prod.excess (treeActive d K t) (treeRate d K W)
      (correctedTreeWeights d K W advice loss t) (advice t) (loss t) e) ≤ _ at hp
    rw [heq, hfilter, Nat.card_Ico] at hp
    have hn : J.1 + J.2 - J.1 = J.2 := by omega
    rw [hn] at hp
    simp only [treeInit, one_div_one_div] at hp
    change (∑ t ∈ Ico J.1 (J.1 + J.2), (correctedTreePlayed d K W advice loss t -
      Part2.Prod.adviceLoss (advice t) (loss t) e)) ≤
      logExperts d K / rate W (logExperts d K) (J.2 : ℝ) +
      4 * rate W (logExperts d K) (J.2 : ℝ) * W ^ 2 * (J.2 : ℝ) at hp
    rw [long_block_tuning hW hA hm hl] at hp
    exact hp
  · calc
      _ ≤ ∑ _t ∈ Ico J.1 (J.1 + J.2), 2 * W := by
        apply sum_le_sum
        intro t ht
        have ht' := mem_Ico.mp ht
        exact (abs_le.mp (hspan t (by omega) e (by simp [treeActive, e, ht'.1, ht'.2]))).2
      _ = 2 * W * (J.2 : ℝ) := by simp [mul_comm]
      _ ≤ _ := short_block_tuning hW.le hA.le hm.le (le_of_not_ge hl)

/-- The original 32W sqrt(n A_d) bound for every interval and comparator,
from actual tree experts and actual nonnegative multiplicative updates. -/
theorem correctedTree_interval_regret {d K T : ℕ} {W : ℝ} (hK : 2 ≤ K) (hW : 0 < W)
    (hT : T ≤ 2 ^ d) (advice : ℕ → TreeExpert d K → Fin K → ℝ) (loss : ℕ → Fin K → ℝ)
    (hpair : ∀ t < T, ∀ i ∈ treeActive d K t, ∀ j ∈ treeActive d K t,
      |Part2.Prod.adviceLoss (advice t) (loss t) i - Part2.Prod.adviceLoss (advice t) (loss t) j| ≤ 2 * W)
    (hdom : ∀ t < T, ∀ e ∈ treeActive d K t,
      Part2.Prod.adviceLoss (advice t) (loss t) e ≤ loss t e.2)
    (u v : ℕ) (huv : u ≤ v) (hv : v ≤ T) (k : Fin K) :
    (∑ t ∈ Ico u v, (correctedTreePlayed d K W advice loss t - loss t k)) ≤
      32 * W * Real.sqrt (((v - u : ℕ) : ℝ) * logExperts d K) := by
  have h := dyadic_interval_bound d 0 u v (Nat.zero_le _) huv (by omega)
    (fun t => correctedTreePlayed d K W advice loss t - loss t k)
    (4 * W * Real.sqrt (logExperts d K)) (by positivity) (by
      intro J hJ hStart hEnd
      calc
        _ ≤ ∑ t ∈ Ico J.1 (J.1 + J.2), (correctedTreePlayed d K W advice loss t -
            Part2.Prod.adviceLoss (advice t) (loss t) (⟨J, hJ⟩, k)) := by
          apply sum_le_sum
          intro t ht
          have ht' := mem_Ico.mp ht
          have hd := hdom t (by omega) (⟨J, hJ⟩, k) (by simp [treeActive, ht'.1, ht'.2])
          linarith
        _ ≤ _ := correctedTree_block_bound hK hW hT advice loss hpair J hJ (by omega) k)
  rw [Real.sqrt_mul (Nat.cast_nonneg (v - u))]
  nlinarith

/-- Original proximal points and original ordered transport, coupled to the
actual recursively updated expert mixture, give paper (19) on every interval.
The q equality is the algorithm's pre-action mixture identity, not a regret premise. -/
theorem correctedOriginal_proxy_interval {d K T : ℕ} (hK : 2 ≤ K) {W : ℝ} (hW : 0 < W)
    (hT : T ≤ 2 ^ d) (θ : ℕ → Fin K → ℝ) (r : ℕ → Fin K → Fin K → ℝ)
    (q p b : ℕ → Fin K → ℝ)
    (hr : ∀ t < T, Part2.CND.IsCND (r t))
    (hq : ∀ t < T, q t ∈ stdSimplex ℝ (Fin K)) (hp : ∀ t < T, p t ∈ stdSimplex ℝ (Fin K))
    (hmin : ∀ t < T, IsMinOn (CNDMatrixProx.objective (θ t) (r t) (q t) W)
      (stdSimplex ℝ (Fin K)) (p t))
    (hb : ∀ t < T, ∀ i j, b t j - b t i ≤ W)
    (hqrun : ∀ t < T, q t = Part2.Prod.mixture (treeActive d K t) (treeRate d K W)
      (correctedTreeWeights d K W (numberedAdvice hK W θ r q p) (proxyLoss θ r p b) t)
      (pureAdvice (fun e : TreeExpert d K => e.2)))
    (u v : ℕ) (huv : u ≤ v) (hv : v ≤ T) (k : Fin K) :
    (∑ t ∈ Ico u v, ((∑ j, p t j * proxyLoss θ r p b t j) - proxyLoss θ r p b t k)) ≤
      32 * W * Real.sqrt (((v - u : ℕ) : ℝ) * logExperts d K) := by
  have hgeom (t : ℕ) (ht : t < T) := numbered_rows_geometry (d := d) hK hW.le
    (θ t) (r t) (q t) (p t) (b t) (hr t ht) (hq t ht) (hp t ht) (hmin t ht) (hb t ht)
  have hpair : ∀ t < T, ∀ i ∈ treeActive d K t, ∀ j ∈ treeActive d K t,
      |Part2.Prod.adviceLoss (numberedAdvice hK W θ r q p t) (proxyLoss θ r p b t) i -
        Part2.Prod.adviceLoss (numberedAdvice hK W θ r q p t) (proxyLoss θ r p b t) j| ≤ 2 * W := by
    intro t ht i _ j _
    exact (hgeom t ht).1 i j
  have hdom : ∀ t < T, ∀ e ∈ treeActive d K t,
      Part2.Prod.adviceLoss (numberedAdvice hK W θ r q p t) (proxyLoss θ r p b t) e ≤ proxyLoss θ r p b t e.2 := by
    intro t ht e _
    exact (hgeom t ht).2 e
  have hplayed (t : ℕ) (ht : t < T) :
      correctedTreePlayed d K W (numberedAdvice hK W θ r q p) (proxyLoss θ r p b) t =
      ∑ j, p t j * proxyLoss θ r p b t j := by
    unfold correctedTreePlayed Part2.Prod.mixtureLoss
    apply sum_congr rfl
    intro j _
    congr 1
    change Part2.Prod.mixture (treeActive d K t) (treeRate d K W)
      (correctedTreeWeights d K W (numberedAdvice hK W θ r q p) (proxyLoss θ r p b) t)
      (fun e j => numberedMatrix hK W (θ t) (r t) (q t) (p t) e.2 j) j = p t j
    rw [mixture_remap]
    rw [← hqrun t ht]
    exact ExactGreedyTransport.exactRemap_consistent (q t) (p t) _ W (armNonempty hK)
      (hq t ht).1 (hp t ht).1 ((hq t ht).2.trans (hp t ht).2.symm) j
  have h := correctedTree_interval_regret hK hW hT (numberedAdvice hK W θ r q p) (proxyLoss θ r p b)
    hpair hdom u v huv hv k
  convert h using 1
  apply sum_congr rfl
  intro t ht
  rw [hplayed t (by have := (mem_Ico.mp ht).2; omega)]


end Part2.CNDProd
