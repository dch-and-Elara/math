import Affine.BandFormula
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

variable {K : Type*} [Field K] [Fintype K]

def scalar (a : ℝ) (n : ℕ) :=
  if n = 0 then 3*a^2-2*a^3 else if n = 1 then 2*variance a else if n = 2 then 1-2*a else -2

def factor (b : K → ℝ) (a : ℝ) (S : Finset (Fin 3)) (i : Fin 3) (x : K) :=
  if i ∈ S then b x-a else 1

def piece (b : K → ℝ) (a : ℝ) (S : Finset (Fin 3)) (x : Fin 3 → K) :=
  scalar a S.card * (factor b a S 0 (x 0)*factor b a S 1 (x 1)*factor b a S 2 (x 2))

lemma expand_vote (b : K → ℝ) (a : ℝ) : majority b = ∑ S, piece b a S := by
  funext x
  rw [Finset.sum_apply,three_masks_sum]
  simp [majority,vote,piece,factor,scalar,variance]
  ring

lemma project_piece (b : K → ℝ) (a : ℝ) (ha : (𝔼 x, b x) = a)
    (J S : Finset (Fin 3)) (x : Fin 3 → K) :
    posterior J (piece b a S) x = if S ⊆ J then piece b a S x else 0 := by
  let H := factor b a S
  have hh (i : Fin 3) : retainMean J i (H i) x =
      if i ∈ S ∧ i ∉ J then 0 else H i (x i) := by
    by_cases hi : i ∈ S <;> by_cases hj : i ∈ J <;>
      simp [retainMean,H,factor,hi,hj,expect_sub_distrib,ha]
  have he : posterior J (piece b a S) x = scalar a S.card *
      (retainMean J 0 (H 0) x * retainMean J 1 (H 1) x * retainMean J 2 (H 2) x) := by
    rw [← posterior_triple_product,posterior_splice,posterior_splice, mul_expect]
    rfl
  rw [he,hh,hh,hh]
  by_cases hs : S ⊆ J
  · have hn (i : Fin 3) : ¬ (i ∈ S ∧ i ∉ J) := fun h => h.2 (hs h.1)
    simp only [hs,hn,ite_true,ite_false]
    rfl
  rw [ite_eq_right hs]
  obtain ⟨i,hi,hj⟩ := not_subset.mp hs
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl <;>
    simp [hi,hj]

lemma vote_component (b : K → ℝ) (a : ℝ) (ha : (𝔼 x, b x) = a)
    (S : Finset (Fin 3)) : component S (majority b) = piece b a S := by
  funext x
  have he (J : Finset (Fin 3)) :
      posterior J (majority b) x = ∑ T ∈ Iic J, piece b a T x := by
    change posteriorLin J (majority b) x = _
    rw [expand_vote b a,map_sum,Finset.sum_apply]
    change (∑ T, posterior J (piece b a T) x) = _
    simp_rw [project_piece b a ha,← sum_filter]
    congr 1
    ext T
    simp
  exact congrFun (unique_subsetDifference (fun J => posterior J (majority b) x)
    (fun T => piece b a T x) he).symm S

theorem vote_mass (b : K → ℝ) (a : ℝ) (hb : BoolValued b) (ha : (𝔼 x, b x) = a)
    (S : Finset (Fin 3)) :
    supportMass (majority b) S = scalar a S.card ^ 2 * variance a ^ S.card := by
  have he (x : K) : (b x-a)^2 = (1-2*a)*b x+a^2 := by
    rcases hb x with h|h <;> rw [h] <;> ring
  have hv (i : Fin 3) : (𝔼 x, factor b a S i x ^ 2) = if i ∈ S then variance a else 1 := by
    by_cases hi : i ∈ S
    · simp only [factor,hi,ite_true,he,expect_add_distrib,← mul_expect,
        Fintype.expect_const,ha,variance]
      ring
    simp [factor,hi]
  have hp : variance a ^ S.card = ∏ i : Fin 3, if i ∈ S then variance a else 1 := by
    rw [← prod_filter]
    simp
  rw [supportMass_component_norm,vote_component b a ha,mean_triple_vec,hp,Fin.prod_univ_three]
  simp only [piece,tripleVec_zero,tripleVec_one,tripleVec_two,mul_pow,← mul_expect,
    ← expect_mul,hv]

theorem cut_masses (h : p = 2*m+1) (S : Finset (Fin 3)) :
    let a := (m:ℝ)/p
    let v := variance a
    let M := supportMass (majority (cut m : ZMod p → ℝ)) S
    (S.card = 1 → M = 4*v^3) ∧ (S.card = 2 → M = v^2/p^2 ∧ M = 4*v^3/(p^2-1)) ∧
    (S.card = 3 → M = 4*v^3) := by
  have hb : BoolValued (cut m : ZMod p → ℝ) := by intro x; unfold cut; split <;> simp
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' : (p:ℝ)^2-1 ≠ 0 := by nlinarith
  have he : (p:ℝ) = 2*m+1 := by exact_mod_cast h
  dsimp only
  rw [vote_mass _ _ hb (cut_mean (by omega))]
  refine ⟨fun h1 => ?_,fun h2 => ?_, fun h3 => ?_⟩
  · norm_num [h1,scalar]; ring
  · norm_num [h2,scalar]
    constructor
    · rw [he]; field_simp; ring
    · rw [eq_div_iff hp',he,variance]
      field_simp
      ring
  · norm_num [h3,scalar]

#print axioms vote_mass
#print axioms cut_masses
end
end Affine.FiniteAlphabet.High
