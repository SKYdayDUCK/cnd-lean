import Part2.PseudoNoise
import ExactGreedyTransport
import CNDMatrixProx
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Finset MeasureTheory
namespace Part2.PaperBridge

/-- A fresh uniform seed on [0,1] is integrated after the physical inputs are fixed. -/
def quantize (l x h u : ℝ) :=
  if x = l ∨ x = h then x else if u ≤ (x-l)/(h-l) then h else l

theorem grid_point (l x h u : ℝ) (hx : x = l ∨ x = h) : quantize l x h u = x :=
  if_pos hx

theorem unbiased (l x h : ℝ) (hl : l ≤ x) (hh : x ≤ h) (hw : l < h) :
    (∫ u in Set.Icc (0:ℝ) 1, quantize l x h u) = x := by
  by_cases hx : x = l ∨ x = h
  · simp only [grid_point l x h _ hx, setIntegral_const, Real.volume_real_Icc_of_le
      (by norm_num : (0:ℝ) ≤ 1), sub_zero, one_smul]
  let p := (x-l)/(h-l)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hw.le)
  have h1 : p ≤ 1 := (div_le_one (sub_pos.mpr hw)).mpr (by linarith)
  have hq : quantize l x h = fun u =>
      (Set.Iic p).indicator (fun _ : ℝ => h-l) u + l := by
    funext u
    by_cases hu : u ≤ p
    · simp only [quantize,if_neg hx,if_pos (show u ≤ (x-l)/(h-l) from hu),
        Set.indicator_of_mem (Set.mem_Iic.mpr hu),sub_add_cancel]
    · simp [quantize, hx, p, Set.indicator,show ¬u ≤ (x-l)/(h-l) from hu]
  have hs : Set.Icc (0:ℝ) 1 ∩ Set.Iic p = Set.Icc 0 p := by
    ext u; simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Iic]; constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.trans h1⟩,h.2⟩
  have hi : IntegrableOn ((Set.Iic p).indicator (fun _ : ℝ => h-l)) (Set.Icc (0:ℝ) 1) volume :=
    (integrableOn_const (measure_Icc_lt_top.ne)).indicator measurableSet_Iic
  rw [hq, integral_add hi (integrableOn_const (measure_Icc_lt_top.ne)),setIntegral_indicator measurableSet_Iic,
    hs,setIntegral_const,setIntegral_const,Real.volume_real_Icc_of_le hp,
    Real.volume_real_Icc_of_le (by norm_num : (0:ℝ)≤1)]
  simp [p, smul_eq_mul,div_mul_cancel₀ _ (sub_pos.mpr hw).ne']

theorem error_bound (l x h u : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
    |quantize l x h u - x| ≤ h-l := by
  unfold quantize
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- With one server, both weighted and selected costs equal the comparison cost. -/
theorem singleton_pseudo (I : Finset ℕ) (p d : ℕ → Fin 1 → ℝ) (path : ℕ → Fin 1)
    (hp : ∀ t ∈ I, ∑ i, p t i = 1) :
    (∑ t ∈ I, ((∑ i, p t i * d t i) - d t (path t))) = 0 := by
  refine sum_eq_zero fun t ht => ?_
  have h : p t 0 = 1 := by simpa only [Fin.sum_univ_one] using hp t ht
  rw [Fin.sum_univ_one, h, one_mul, Subsingleton.elim (path t) (0 : Fin 1), sub_self]

/-- If already present, read the current code. Otherwise read the second code. -/
theorem decode (other : ℕ) (joined : Bool) (code : ℕ → ℝ) :
    let actual := other + if joined then 1 else 0
    (if joined then code actual else code (actual+1)) = code (other+1) := by
  cases joined <;> simp

theorem strict_change (a b u v : ℝ) : b+v < a+u ↔ b-a < u-v := by constructor <;> intro h <;> linarith

theorem stable_choice {K : Type*} (d u : K → ℝ) (k : K) (g : ℝ)
    (gap : ∀ i, i ≠ k → g ≤ d i-d k) (drift : ∀ i, i ≠ k → u k-u i < g) :
    ∀ i, i ≠ k → d k+u k < d i+u i := by
  intro i hi
  linarith [gap i hi,drift i hi]

theorem path_minimum {K : Type*} [Fintype K] [Nonempty K] (T : ℕ)
    (p d : ℕ → K → ℝ) (k : ℕ → K) (hk : ∀ t<T, ∀ i, d t (k t) ≤ d t i) :
    (∑ t ∈ range T, ((∑ i, p t i * d t i) - d t (k t))) =
    ∑ t ∈ range T, ((∑ i, p t i * d t i) - univ.inf' univ_nonempty (d t)) := by
  apply sum_congr rfl
  intro t ht
  rw [show univ.inf' univ_nonempty (d t) = d t (k t) from le_antisymm
    (inf'_le _ (mem_univ _)) (le_inf' _ _ fun i _ => hk t (mem_range.mp ht) i)]

theorem per_request {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : I → Set Ω)
    (eps : I → ℝ) (loss bound : I → Ω → ℝ) (count : Ω → ℝ)
    (C δ : ℝ) (hC : 0 ≤ C) (hc : ∀ ω, 0 < count ω)
    (hδ : ∑ i, eps i ≤ δ) (he : ∀ i, μ.real (good i)ᶜ ≤ eps i)
    (hl : ∀ i ω, ω ∈ good i → loss i ω ≤ bound i ω) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ δ ∧ ∀ ω ∈ G,
      C*(∑ i, loss i ω)/count ω ≤ C*(∑ i, bound i ω)/count ω := by
  let bad := ⋃ i, (good i)ᶜ
  refine ⟨(toMeasurable μ bad)ᶜ,(measurableSet_toMeasurable μ _).compl,?_,?_⟩
  · have hh := (measureReal_iUnion_fintype_le (μ:=μ) fun i => (good i)ᶜ).trans
      ((sum_le_sum (fun i _ => he i)).trans hδ)
    simpa only [bad,compl_compl,measureReal_def,measure_toMeasurable] using hh
  intro ω hw
  apply div_le_div_of_nonneg_right _ (hc ω).le
  apply mul_le_mul_of_nonneg_left _ hC
  refine sum_le_sum fun i _ => hl i ω ?_
  by_contra hn
  exact hw (subset_toMeasurable μ bad (Set.mem_iUnion.mpr ⟨i,hn⟩))

open CNDMatrixProx ExactGreedyTransport

/-- In the zero-private-cost submodel used in M1, the canonical proximal
decision is the expert mixture and its exact transport leaves every row fixed. -/
theorem zero_private_remap {n : ℕ} (q : Fin n → ℝ) (W : ℝ) (hw : 0 < W)
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hr : CND.IsCND (fun _ _ : Fin n => (0 : ℝ)))
    (hne : (univ : Finset (Fin n)).Nonempty) :
    let p := minimumNormProx (fun _ => 0) (fun _ _ => 0) q W hr hw.le hq
    p = q ∧ ∀ i j, exactRemap q p (fun _ => 0) W hne i j = if i = j then 1 else 0 := by
  intro p
  have hopt : objective (fun _ => 0) (fun _ _ => 0) q W p ≤
      objective (fun _ => 0) (fun _ _ => 0) q W q :=
    (minimumNormProx_spec (fun _ => 0) _ q W hr hw.le hq).1.2 hq
  simp [objective,CND.potential,CND.quadratic,TVProx.l1] at hopt
  have he : p = q := by
    funext i
    have hn : |p i - q i| ≤ ∑ j, |p j - q j| :=
      single_le_sum (f := fun j => |p j - q j|) (fun j _ => abs_nonneg _) (mem_univ i)
    by_contra hh
    have hp := (abs_pos.mpr (sub_ne_zero.mpr hh)).trans_le hn
    exact (not_lt.mpr hopt) (mul_pos (half_pos hw) hp)
  refine ⟨he,?_⟩
  intro i j
  rw [he]
  have hf : orderedFlow q q i j = 0 := by
    by_contra h
    exact lt_irrefl _ (orderedFlow_edge q q i j h).1
  by_cases hz : q i = 0
  · simp [exactRemap,hz,hw.le]
  by_cases heq : i = j
  · subst j
    simp [exactRemap,hz,orderedPlan,hf]
  · simp [exactRemap,hz,orderedPlan,hf,heq]

end Part2.PaperBridge
