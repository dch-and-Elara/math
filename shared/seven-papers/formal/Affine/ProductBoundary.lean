import Affine.RingDecomposition
import Mathlib.Order.Prod.Lex.Basic

open scoped BigOperators Matrix
open Finset Matrix

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false

variable {X A B ι : Type*}

def BoolValued (f : X → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

noncomputable def pointIndicator [DecidableEq X] (a : X) (x : X) : ℝ :=
  if x = a then 1 else 0

theorem pointIndicator_bool [DecidableEq X] (a : X) : BoolValued (pointIndicator a) := by
  intro x
  by_cases hx : x = a <;> simp [pointIndicator, hx]

theorem pointIndicator_variance_pos [Fintype X] [DecidableEq X] [Nontrivial X] (a : X) :
    0 < uniformVariance (pointIndicator a) := by
  let f := pointIndicator a
  have hf := pointIndicator_bool a
  have hn (x : X) : 0 ≤ f x := (hf x).elim (fun h => by simp [f, ← h]) (fun h => by
    change 0 ≤ pointIndicator a x
    norm_num [h])
  have hle (x : X) : f x ≤ 1 := by
    change pointIndicator a x ≤ 1
    rcases hf x with h|h <;> norm_num [h]
  have hpos : 0 < 𝔼 x, f x := by
    apply lt_of_le_of_ne (expect_nonneg fun x _ => hn x)
    intro h
    have he := (Fintype.expect_eq_zero_iff_of_nonneg hn).mp h.symm
    have hv := congrFun he a
    norm_num [f, pointIndicator] at hv
  have hlt : (𝔼 x, f x) < 1 := by
    have h : 0 < (𝔼 x, (1 - f x)) := by
      apply lt_of_le_of_ne (expect_nonneg fun x _ => sub_nonneg.mpr (hle x))
      intro hzero
      obtain ⟨z,hz⟩ := exists_ne a
      have he := (Fintype.expect_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hle x))).mp hzero.symm
      have hv := congrFun he z
      norm_num [f, pointIndicator, hz] at hv
    simpa [expect_sub_distrib] using h
  have hs (x : X) : f x ^ 2 = f x := by
    change pointIndicator a x ^ 2 = pointIndicator a x
    rcases hf x with h|h <;> norm_num [h]
  change 0 < (𝔼 x, f x ^ 2) - (𝔼 x, f x)^2
  simp only [hs, sub_pos]
  simpa [pow_two] using mul_lt_mul_of_pos_left hlt hpos

/-- Swaps only the second alphabet factors between the two groups. -/
def swapSecond (x : Fin 2 → A × B) : Fin 2 → A × B :=
  pairVec ((x 0).1,(x 1).2) ((x 1).1,(x 0).2)

@[simp] theorem swapSecond_zero (x : Fin 2 → A × B) :
    swapSecond x 0 = ((x 0).1,(x 1).2) := rfl

@[simp] theorem swapSecond_one (x : Fin 2 → A × B) :
    swapSecond x 1 = ((x 1).1,(x 0).2) := rfl

theorem swapSecond_involutive : Function.Involutive (swapSecond (A := A) (B := B)) := by
  intro x
  funext i
  fin_cases i <;> simp

def swapSecondAddEquiv [Add A] [Add B] : (Fin 2 → A × B) ≃+ (Fin 2 → A × B) where
  toEquiv := ⟨swapSecond,swapSecond,swapSecond_involutive,swapSecond_involutive⟩
  map_add' _ _ := by funext i; fin_cases i <;> rfl

section Matrix

variable [CommRing A] [CommRing B]

def swapSecondMatrix : Matrix (Fin 2) (Fin 2) (A × B) :=
  !![(1,0),(0,1);(0,1),(1,0)]

theorem swapSecondMatrix_det : IsUnit (swapSecondMatrix (A := A) (B := B)).det := by
  rw [swapSecondMatrix, Matrix.det_fin_two_of]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(1,-1), ?_⟩
  ext <;> simp

theorem swapSecondMatrix_apply (x : Fin 2 → A × B) :
    affineMap swapSecondMatrix 0 x = swapSecond x := by
  funext i
  fin_cases i <;> ext <;>
    simp [affineMap, swapSecondMatrix, dotProduct, Fin.sum_univ_two]

end Matrix

section Boundary

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem split_joined_strict (a : A → ℝ) (b : B → ℝ)
    (ha : 0 < uniformVariance a) (hb : 0 < uniformVariance b) :
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ (splitProduct a b) <
      resamplingNoise ρ (joinedProduct a b)) ∧
    (∀ α : ℝ, 0 < α → degreeMoment α (joinedProduct a b) <
      degreeMoment α (splitProduct a b)) := by
  obtain ⟨hm,hq,hd⟩ := two_group_split_joined a b
  constructor
  · intro ρ hρ hρ'
    apply sub_pos.mp
    rw [noise_two_difference _ _ hm hq, hd, show ρ - ρ ^ 2 = ρ * (1 - ρ) by ring]
    exact mul_pos (mul_pos hρ (sub_pos.mpr hρ')) (mul_pos ha hb)
  · intro α hα
    apply sub_pos.mp
    rw [moment_two_difference _ _ hm hq, hd]
    exact mul_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)) (mul_pos ha hb)

@[instance_reducible] noncomputable def priorityOrder {X : Type*} [Fintype X] (f : X → ℝ) : LinearOrder X := by
  let e := Fintype.equivFin X
  exact LinearOrder.lift' (fun x => toLex (f x,e x))
    (fun x y h => e.injective (congrArg (fun u => (ofLex u).2) h))

theorem priority_mono {X : Type*} [Fintype X] (f : X → ℝ) :
    @Monotone X ℝ (priorityOrder f).toPreorder _ f := by
  intro x y h
  change toLex (f x,Fintype.equivFin X x) ≤ toLex (f y,Fintype.equivFin X y) at h
  rcases Prod.Lex.toLex_le_toLex.mp h with h|⟨h,_⟩
  · exact h.le
  · exact h.le

@[instance_reducible] noncomputable def splitOrder (a : A → ℝ) (b : B → ℝ) (i : Fin 2) : LinearOrder (A × B) :=
  if i = 0 then priorityOrder (fun z => 2 * a z.1 + b z.2) else priorityOrder (fun z => b z.2)

private theorem splitOrder_left {a : A → ℝ} {b : B → ℝ} (ha : BoolValued a) (hb : BoolValued b)
    {x y : A × B} (h : @LE.le _ (splitOrder a b 0).toLE x y) :
    a x.1 ≤ a y.1 ∧ a x.1 * b x.2 ≤ a y.1 * b y.2 := by
  have hc : 2 * a x.1 + b x.2 ≤ 2 * a y.1 + b y.2 :=
    priority_mono (fun z : A × B => 2 * a z.1 + b z.2) (by
      have he : splitOrder a b 0 = priorityOrder (fun z => 2 * a z.1 + b z.2) := by
        unfold splitOrder
        rw [ite_eq_left rfl]
      rwa [he] at h)
  rcases ha x.1 with hax|hax <;> rcases ha y.1 with hay|hay <;>
    rcases hb x.2 with hbx|hbx <;> rcases hb y.2 with hby|hby <;>
    simp only [hax,hay,hbx,hby] at * <;> norm_num at *

theorem split_joined_monotone (a : A → ℝ) (b : B → ℝ) (ha : BoolValued a) (hb : BoolValued b) :
    OrderedCoordinates (splitOrder a b) (splitProduct a b) ∧
    OrderedCoordinates (splitOrder a b) (joinedProduct a b) := by
  have ha0 (x : A) : 0 ≤ a x := (ha x).elim (fun h => by rw [h]) (fun h => h.symm ▸ zero_le_one)
  have hb0 (x : B) : 0 ≤ b x := (hb x).elim (fun h => by rw [h]) (fun h => h.symm ▸ zero_le_one)
  constructor
  · intro i x u v huv
    fin_cases i
    · simpa [splitProduct] using mul_le_mul_of_nonneg_right (splitOrder_left ha hb huv).1 (hb0 (x 1).2)
    · have hb' : b u.2 ≤ b v.2 := priority_mono (fun z : A × B => b z.2)
        (by
          change @LE.le _ (splitOrder a b 1).toLE u v at huv
          have he : splitOrder a b 1 = priorityOrder (fun z => b z.2) := by
            unfold splitOrder
            rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
          rwa [he] at huv)
      simpa [splitProduct] using mul_le_mul_of_nonneg_left hb' (ha0 (x 0).1)
  · intro i x u v huv
    fin_cases i
    · simpa [joinedProduct] using (splitOrder_left ha hb huv).2
    · simp [joinedProduct]

theorem split_joined_bool (a : A → ℝ) (b : B → ℝ) (ha : BoolValued a) (hb : BoolValued b) :
    BoolValued (splitProduct a b) ∧ BoolValued (joinedProduct a b) := by
  constructor <;> intro x
  · rcases ha (x 0).1 with hx|hx <;> rcases hb (x 1).2 with hy|hy <;>
      simp [splitProduct,hx,hy]
  · rcases ha (x 0).1 with hx|hx <;> rcases hb (x 0).2 with hy|hy <;>
      simp [joinedProduct,hx,hy]

end Boundary

theorem ordered_alphabet_equiv [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype A]
    [AddGroup X] [AddGroup A] (e : X ≃ A) (ord : ι → LinearOrder A) (f : (ι → A) → ℝ)
    (hf : OrderedCoordinates ord f) :
    OrderedCoordinates (fun i => @LinearOrder.lift' _ _ (ord i) e e.injective)
      (fun x => f (e ∘ x)) := by
  intro i x a b hab
  have he (c : X) : e ∘ Function.update x i c = Function.update (e ∘ x) i (e c) := by
    funext j
    by_cases h : j = i <;> simp [h, Function.comp_def]
  simp only [he]
  exact hf i (e ∘ x) hab

theorem nonlocal_arbitrary_order_counterexample {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] (hnl : ¬ IsLocalRing R) :
    ∃ (ord : Fin 2 → LinearOrder R) (L : Matrix (Fin 2) (Fin 2) R) (f : (Fin 2 → R) → ℝ),
      IsUnit L.det ∧ BoolValued f ∧ OrderedCoordinates ord f ∧
      let g := f ∘ affineMap L 0
      BoolValued g ∧ OrderedCoordinates ord g ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ f < resamplingNoise ρ g) ∧
      (∀ α : ℝ, 0 < α → degreeMoment α g < degreeMoment α f) := by
  classical
  obtain ⟨A,B,_,_,_,_,_,_,⟨e⟩⟩ := nonlocal_product_decomposition R hnl
  let a := pointIndicator (0 : A)
  let b := pointIndicator (0 : B)
  let F := splitProduct a b
  let G := joinedProduct a b
  let L := (swapSecondMatrix (A := A) (B := B)).map e.symm
  let f (x : Fin 2 → R) := F (e ∘ x)
  have hL : IsUnit L.det := by
    rw [show L.det = e.symm (swapSecondMatrix (A := A) (B := B)).det from
      (e.symm.map_det _).symm]
    exact IsUnit.map e.symm.toRingHom swapSecondMatrix_det
  have hmap (x : Fin 2 → R) : e ∘ affineMap L 0 x = swapSecond (e ∘ x) := by
    rw [← swapSecondMatrix_apply]
    funext i
    simp [L, affineMap, mulVec, dotProduct, Function.comp_def]
  have hG : f ∘ affineMap L 0 = fun x => G (e ∘ x) := by
    funext x
    change F (e ∘ affineMap L 0 x) = G (e ∘ x)
    rw [hmap]
    rfl
  obtain ⟨hmF,hmG⟩ := split_joined_monotone a b (pointIndicator_bool _) (pointIndicator_bool _)
  obtain ⟨hbF,hbG⟩ := split_joined_bool a b (pointIndicator_bool _) (pointIndicator_bool _)
  obtain ⟨hn,hm⟩ := split_joined_strict a b (pointIndicator_variance_pos _) (pointIndicator_variance_pos _)
  refine ⟨_,L,f,hL,fun x => hbF _,ordered_alphabet_equiv e.toEquiv _ F hmF,?_⟩
  dsimp only
  rw [hG]
  refine ⟨fun x => hbG _,ordered_alphabet_equiv e.toEquiv _ G hmG,?_,?_⟩
  · intro ρ hρ hρ'
    change resamplingNoise ρ (fun x => F (e.toEquiv ∘ x)) <
      resamplingNoise ρ (fun x => G (e.toEquiv ∘ x))
    rw [resamplingNoise_alphabet_equiv, resamplingNoise_alphabet_equiv]
    exact hn ρ hρ hρ'
  · intro α hα
    change degreeMoment α (fun x => G (e.toEquiv ∘ x)) <
      degreeMoment α (fun x => F (e.toEquiv ∘ x))
    rw [degreeMoment_alphabet_equiv, degreeMoment_alphabet_equiv]
    exact hm α hα

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.nonlocal_arbitrary_order_counterexample
