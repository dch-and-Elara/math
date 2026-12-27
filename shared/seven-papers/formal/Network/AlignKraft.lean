import Network.AlignGaussian
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
namespace Network.Align
open Finset Real MeasureTheory Filter
open scoped ENNReal _root_.Topology
variable {B I : Type} [Fintype B] [Fintype I]

abbrev Word (B : Type) := B → ℕ × ℕ
def value (p : ℕ × ℕ) : ℝ := p.1 - (p.2 : ℝ)
def length (p : ℕ × ℕ) : ℝ := p.1 + (p.2 : ℝ)
def weight (q : Word B) := ∑ j, length (q j)
def toll (a : ℝ) := -(2 * log (1-exp (-a)))
def price (a : ℝ) (q : Word B) := a * weight q + size B * toll a

theorem toll_pos {a : ℝ} (ha : 0 < a) : 0 < toll a := by
  have h := exp_pos (-a)
  have h' := exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  unfold toll
  linarith [log_neg (show 0 < 1 - exp (-a) by linarith) (by linarith)]
theorem toll_zero : Tendsto toll atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
  unfold toll
  simpa using ((h.log (by norm_num)).const_mul 2).neg

theorem scalar_round (x : ℝ) : ∃ p : ℕ × ℕ, |x - value p| ≤ 1 ∧ length p ≤ x^2 := by
  have h (y : ℝ) (hy : 0 ≤ y) : (⌊y⌋₊:ℝ) ≤ y^2 := by
    by_cases h' : y < 1
    · rw [Nat.floor_eq_zero.mpr h', Nat.cast_zero]; positivity
    exact (Nat.floor_le hy).trans (by nlinarith)
  by_cases hx : 0 ≤ x
  · refine ⟨(⌊x⌋₊,0), ?_, ?_⟩
    · simp only [value,Nat.cast_zero,sub_zero]
      exact abs_le.mpr (by constructor <;> linarith [Nat.floor_le hx,Nat.lt_floor_add_one x])
    · simpa [length] using h x hx
  · have hn : 0 ≤ -x := by linarith
    refine ⟨(0,⌊-x⌋₊),?_,?_⟩
    · simp only [value,Nat.cast_zero]
      exact abs_le.mpr (by constructor <;> linarith [Nat.floor_le hn,Nat.lt_floor_add_one (-x)])
    · simpa [length] using h (-x) hn

private lemma single_mass {a : ℝ} (ha : 0 < a) (s : Finset (ℕ × ℕ)) :
    ∑ p ∈ s, exp (-(a * length p + toll a)) ≤ 1 := by
  let r := exp (-a)
  have hr : 0 < r := exp_pos _
  have h1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  let f (i : ℕ) := (1-r)*r^i
  have hf (i) : 0 ≤ f i := mul_nonneg (by linarith) (by positivity)
  have hb (t : Finset ℕ) : ∑ i ∈ t, f i ≤ 1 := by
    have hs := (hasSum_geometric_of_lt_one hr.le h1).mul_left (1-r)
    rw [mul_inv_cancel₀ (by linarith : 1-r ≠ 0)] at hs
    exact (hs.summable.sum_le_tsum t (fun i _ => hf i)).trans_eq hs.tsum_eq
  have eq (p : ℕ × ℕ) : exp (-(a * length p + toll a)) = f p.1 * f p.2 := by
    have he : -(a * length p + toll a) =
        (log (1-r) + p.1*(-a)) + (log (1-r) + p.2*(-a)) := by
      unfold length toll r; ring
    rw [he, exp_add, exp_add, exp_add, exp_log (by linarith : 0 < 1-r),
      exp_natCast_mul, exp_natCast_mul]
  simp_rw [eq]
  have hsub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := fun p hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (hf _) (hf _))).trans ?_
  rw [sum_product, ← sum_mul_sum]
  exact (mul_le_of_le_one_left (sum_nonneg (fun _ _ => hf _)) (hb _)).trans (hb _)

theorem kraft {a : ℝ} (ha : 0 < a) (s : Finset (Word B)) :
    ∑ q ∈ s, exp (-price a q) ≤ 1 := by
  classical
  let t := s.biUnion fun q => univ.image q
  let f (_ : B) (p : ℕ × ℕ) := exp (-(a * length p + toll a))
  have hsub : s ⊆ Fintype.piFinset fun _ : B => t := by
    intro q hq
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_biUnion.mpr ⟨q,hq,mem_image_of_mem q (mem_univ i)⟩
  have he (q : Word B) : exp (-price a q) = ∏ i, f i (q i) := by
    unfold f price weight size
    rw [← Real.exp_sum,sum_neg_distrib,sum_add_distrib,← Finset.mul_sum,
      sum_const,card_univ,nsmul_eq_mul]
  simp_rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
    prod_nonneg fun i _ => (exp_pos _).le)).trans ?_
  rw [sum_prod_piFinset t f]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun _ _ => single_mass ha t)

#print axioms kraft
end Network.Align