import Ising.Doob
import Ising.Planar
import Ising.Moments
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Finset.Prod

namespace Ising

open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000

abbrev SquareBox (n : ℕ) := Fin n × Fin n

def gridOffset {n : ℕ} (x y : SquareBox n) : ℤ × ℤ :=
  ((y.1.val : ℤ) - x.1.val, (y.2.val : ℤ) - x.2.val)

def gridDist {n : ℕ} (x y : SquareBox n) : ℕ :=
  max (gridOffset x y).1.natAbs (gridOffset x y).2.natAbs

lemma gridOffset_injective {n : ℕ} (x : SquareBox n) : Function.Injective (gridOffset x) := by
  intro y z h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [gridOffset, sub_left_inj, Int.natCast_inj] at h₁ h₂
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

lemma gridDist_zero {n : ℕ} (x y : SquareBox n) : gridDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold gridDist at h
    have h₁ : (gridOffset x y).1.natAbs = 0 := by omega
    have h₂ : (gridOffset x y).2.natAbs = 0 := by omega
    have he : gridOffset x y = gridOffset x x := by
      simp only [Int.natAbs_eq_zero] at h₁ h₂
      rw [show gridOffset x x = (0,0) from by simp [gridOffset]]
      exact Prod.ext h₁ h₂
    exact (gridOffset_injective x he).symm
  · rintro rfl
    simp [gridDist, gridOffset]

lemma gridDist_lt {n : ℕ} (x y : SquareBox n) : gridDist x y < n := by
  have h₁ := Int.natAbs_coe_sub_coe_le_of_le
    (Nat.le_pred_of_lt y.1.isLt) (Nat.le_pred_of_lt x.1.isLt)
  have h₂ := Int.natAbs_coe_sub_coe_le_of_le
    (Nat.le_pred_of_lt y.2.isLt) (Nat.le_pred_of_lt x.2.isLt)
  have hn := x.1.isLt
  change (gridOffset x y).1.natAbs ≤ n-1 at h₁
  change (gridOffset x y).2.natAbs ≤ n-1 at h₂
  unfold gridDist
  omega

theorem grid_shell_card {n : ℕ} (x : SquareBox n) {r : ℕ} (hr : 0 < r) :
    ((univ : Finset (SquareBox n)).filter fun y ↦ gridDist x y = r).card ≤ 12*r := by
  classical
  let E : Finset ℤ := {-(r:ℤ), (r:ℤ)}
  let I : Finset ℤ := Icc (-(r:ℤ)) (r:ℤ)
  let A := (univ : Finset (SquareBox n)).filter fun y ↦ gridDist x y = r
  have hI (z : ℤ) (hz : z.natAbs ≤ r) : z ∈ I := by
    apply mem_Icc.mpr
    apply abs_le.mp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hz
  have hE (z : ℤ) (hz : z.natAbs = r) : z ∈ E := by
    have hh : |z| = (r:ℤ) := by rw [Int.abs_eq_natAbs, hz]
    by_cases he : 0 ≤ z
    · rw [abs_of_nonneg he] at hh
      simp [E, hh]
    · rw [abs_of_neg (lt_of_not_ge he)] at hh
      have : z = -(r:ℤ) := by omega
      simp [E, this]
  have hsub : A.image (gridOffset x) ⊆ E ×ˢ I ∪ I ×ˢ E := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have ht : gridDist x y = r := (mem_filter.mp hy).2
    unfold gridDist at ht
    let a := (gridOffset x y).1
    let b := (gridOffset x y).2
    change max a.natAbs b.natAbs = r at ht
    have ha : a.natAbs ≤ r := by omega
    have hb : b.natAbs ≤ r := by omega
    by_cases ha' : a.natAbs = r
    · exact mem_union_left _ (mem_product.mpr ⟨hE a ha', hI b hb⟩)
    · have hb' : b.natAbs = r := by omega
      exact mem_union_right _ (mem_product.mpr ⟨hI a ha, hE b hb'⟩)
  have hec : E.card ≤ 2 := card_insert_le _ _ |>.trans (by simp)
  have hic : I.card = 2*r+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  calc
    A.card = (A.image (gridOffset x)).card := (card_image_of_injective _ (gridOffset_injective x)).symm
    _ ≤ (E ×ˢ I ∪ I ×ˢ E).card := card_le_card hsub
    _ ≤ (E ×ˢ I).card + (I ×ˢ E).card := card_union_le _ _
    _ ≤ 2*(2*r+1)+(2*r+1)*2 := by rw [card_product, card_product, hic]; gcongr
    _ ≤ _ := by omega

def squareNeighbor {n : ℕ} (x y : SquareBox n) : Prop :=
  (x.1 = y.1 ∧ (x.2.val+1 = y.2.val ∨ y.2.val+1 = x.2.val)) ∨
  (x.2 = y.2 ∧ (x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val))

lemma squareNeighbor_symm {n : ℕ} (x y : SquareBox n) :
    squareNeighbor x y ↔ squareNeighbor y x := by
  unfold squareNeighbor
  constructor <;> intro h <;>
    exact h.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩)
      (fun h ↦ Or.inr ⟨h.1.symm, h.2.symm⟩)

noncomputable def criticalSquare (n : ℕ) : Interaction (SquareBox n) where
  J x y := by classical exact if squareNeighbor x y then criticalBeta else 0
  symm x y := by classical simp [squareNeighbor_symm x y]
  nonneg x y := by classical split <;> simp [criticalBeta_nonneg]
  diagonal x := by classical simp [squareNeighbor]

noncomputable def squarePlusField {n : ℕ} (x : SquareBox n) : ℝ :=
  criticalBeta * ((if x.1.val = 0 then 1 else 0) + (if x.1.val+1 = n then 1 else 0) +
    (if x.2.val = 0 then 1 else 0) + (if x.2.val+1 = n then 1 else 0))

noncomputable def criticalSquarePlus (n : ℕ) : Law (State (∅ : Finset (SquareBox n)) (fun _ ↦ false)) :=
  gibbs (criticalSquare n) squarePlusField ∅ (fun _ ↦ false)

/-- Sum the pointwise power-law upper bound using the integer shell count. -/
theorem square_correlation_rows (n : ℕ) (hn : 0 < n)
    (J : Interaction (SquareBox n)) {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ x y, x ≠ y → corr J x y ≤ A * (gridDist x y : ℝ) ^ (-1/4 : ℝ))
    (x : SquareBox n) :
    rowSusceptibility J x ≤ (1+12*A)*(n:ℝ)^(7/4:ℝ) := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : corr J x x = 1 := by
    change (zeroLaw J).mean (fun s ↦ spin (s.val x) * spin (s.val x)) = 1
    simp only [← pow_two, spin_sq, Law.mean_const]
  have hs (r : ℕ) (hr : r ∈ range n) :
      ∑ y ∈ univ.filter (fun y ↦ gridDist x y = r), corr J x y ≤
        if r = 0 then 1 else 12*A*(n:ℝ)^(3/4:ℝ) := by
    by_cases h : r = 0
    · have he : univ.filter (fun y ↦ gridDist x y = r) = {x} := by
        ext y
        simp [h, gridDist_zero, eq_comm]
      rw [he, sum_singleton, hx, ite_eq_left h]
    · have hr' : 0 < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
      have hrn : (r : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hr).le
      rw [ite_eq_right h]
      let S := univ.filter (fun y ↦ gridDist x y = r)
      change ∑ y ∈ S, corr J x y ≤ _
      calc
        _ ≤ ∑ _y ∈ S, A*(r:ℝ)^(-1/4:ℝ) := by
          apply sum_le_sum
          intro y hy
          have he : gridDist x y = r := (mem_filter.mp hy).2
          have hxy : x ≠ y := fun hxy ↦ h (he.symm.trans ((gridDist_zero x y).mpr hxy))
          simpa [he] using hp x y hxy
        _ ≤ ((12*r : ℕ) : ℝ) * (A*(r:ℝ)^(-1/4:ℝ)) := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (grid_shell_card x (Nat.pos_of_ne_zero h)))
            (mul_nonneg hA (Real.rpow_nonneg hr'.le _))
        _ = 12*A*(r:ℝ)^(3/4:ℝ) := by
          have he : (r:ℝ)*(r:ℝ)^(-1/4:ℝ) = (r:ℝ)^(3/4:ℝ) := by
            calc
              _ = (r:ℝ)^(1:ℝ)*(r:ℝ)^(-1/4:ℝ) := by rw [Real.rpow_one]
              _ = _ := by rw [← Real.rpow_add hr']; congr 1; norm_num
          rw [Nat.cast_mul, ← he]
          norm_num
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le hrn (by norm_num))
          (by positivity)
  unfold rowSusceptibility
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range n) (g := gridDist x)
    (fun y _ ↦ mem_range.mpr (gridDist_lt x y)) (corr J x)]
  apply (sum_le_sum hs).trans
  rw [← sum_erase_add _ _ (mem_range.mpr hn)]
  have he : (∑ r ∈ (range n).erase 0, if r=0 then (1:ℝ) else 12*A*(n:ℝ)^(3/4:ℝ)) ≤
      (n:ℝ)*(12*A*(n:ℝ)^(3/4:ℝ)) := by
    calc
      _ = ∑ _r ∈ (range n).erase 0, 12*A*(n:ℝ)^(3/4:ℝ) :=
        sum_congr rfl fun r hr ↦ ite_eq_right (mem_erase.mp hr).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast ((card_le_card (erase_subset 0 (range n))).trans_eq (card_range _))
  simp only [ite_true]
  have hnPow : (n:ℝ)*(n:ℝ)^(3/4:ℝ) = (n:ℝ)^(7/4:ℝ) := by
    calc
      _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(3/4:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn']; congr 1; norm_num
  have hpow₁ : 1 ≤ (n:ℝ)^(7/4:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  nlinarith only [he, hpow₁, congrArg (fun z : ℝ ↦ (12*A)*z) hnPow]

end Ising
