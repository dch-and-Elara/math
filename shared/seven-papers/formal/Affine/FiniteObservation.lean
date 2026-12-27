import Affine.Minors
import Affine.Bilinear
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

open scoped BigOperators
open Finset Matrix

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false

variable {ι ω ν γ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [CommRing R]

def affineMap (A : Matrix ι ι R) (b x : ι → R) : ι → R := A *ᵥ x + b

theorem matrix_inverse_cancel (A : Matrix ι ι R) (hA : IsUnit A.det) (x : ι → R) :
    A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]

noncomputable def affineBijection (A : Matrix ι ι R) (b : ι → R) (hA : IsUnit A.det) :
    Equiv.Perm (ι → R) where
  toFun := affineMap A b
  invFun x := A⁻¹ *ᵥ (x - b)
  left_inv x := by
    simp only [affineMap, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
  right_inv x := by simp [affineMap, matrix_inverse_cancel A hA]

abbrev Rest (R : Type*) (S : Finset ι) := ({i : ι // i ∉ S} → R)

def nativeSplit (S : Finset ι) : (ι → R) ≃ (S → R) × Rest R S :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => R)

noncomputable def posterior (S : Finset ι) (f : (ι → R) → ℝ) (x : (ι → R)) : ℝ :=
  𝔼 w : Rest R S, f ((nativeSplit S).symm ((nativeSplit S x).1, w))

noncomputable def revealEval (S : Finset ι) (f : (ι → R) → ℝ) (φ : ℝ → ℝ) : ℝ :=
  𝔼 x, φ (posterior S f x)

noncomputable def profileAt [Fintype ω] (E : (ι → R) ≃ γ × ω)
    (f : (ι → R) → ℝ) (u : γ) : ℝ :=
  𝔼 w, f (E.symm (u, w))

theorem profileAt_congr [Fintype ω] [Fintype ν] (E : (ι → R) ≃ γ × ω)
    (D : (ι → R) ≃ γ × ν) (h : ∀ x, (E x).1 = (D x).1)
    (f : (ι → R) → ℝ) (u : γ) : profileAt E f u = profileAt D f u := by
  have hED (w : ω) : (D (E.symm (u, w))).1 = u := by rw [← h, E.apply_symm_apply]
  have hDE (v : ν) : (E (D.symm (u, v))).1 = u := by rw [h, D.apply_symm_apply]
  let e : ω ≃ ν :=
    { toFun := fun w => (D (E.symm (u, w))).2
      invFun := fun v => (E (D.symm (u, v))).2
      left_inv := fun w => by
        change (E (D.symm (u, (D (E.symm (u, w))).2))).2 = w
        have hp : (u, (D (E.symm (u, w))).2) = D (E.symm (u, w)) :=
          Prod.ext (hED w).symm rfl
        rw [hp, D.symm_apply_apply, E.apply_symm_apply]
      right_inv := fun v => by
        change (D (E.symm (u, (E (D.symm (u, v))).2))).2 = v
        have hp : (u, (E (D.symm (u, v))).2) = E (D.symm (u, v)) :=
          Prod.ext (hDE v).symm rfl
        rw [hp, E.symm_apply_apply, D.apply_symm_apply] }
  apply Fintype.expect_equiv e
  intro w
  change f (E.symm (u, w)) = f (D.symm (u, (D (E.symm (u, w))).2))
  have hp : (u, (D (E.symm (u, w))).2) = D (E.symm (u, w)) :=
    Prod.ext (hED w).symm rfl
  rw [hp, D.symm_apply_apply]

section Ordered
variable [LinearOrder ι] {k : ℕ}

noncomputable def pivotSplit (S : Reveal ι k) : (ι → R) ≃ (Fin k → R) × Rest R S.val :=
  (nativeSplit S.val).trans (Equiv.prodCongr
    (Equiv.arrowCongr (Set.powersetCard.orderIsoOfFin S).toEquiv.symm (Equiv.refl _))
    (Equiv.refl _))

theorem pivotSplit_fst (S : Reveal ι k) (x : (ι → R)) (i : Fin k) :
    (pivotSplit S x).1 i = x (slot S i) := rfl

theorem pivotSplit_snd (S : Reveal ι k) (x : (ι → R)) (i : {j // j ∉ S.val}) :
    (pivotSplit S x).2 i = x i := rfl

theorem pivotSplit_symm_slot (S : Reveal ι k) (u : (Fin k → R)) (w : Rest R S.val)
    (i : Fin k) : (pivotSplit S).symm (u, w) (slot S i) = u i := by
  change (pivotSplit S ((pivotSplit S).symm (u, w))).1 i = u i
  rw [Equiv.apply_symm_apply]

theorem pivotSplit_symm_out (S : Reveal ι k) (u : (Fin k → R)) (w : Rest R S.val)
    {i : ι} (hi : i ∉ S.val) : (pivotSplit S).symm (u, w) i = w ⟨i, hi⟩ := by
  change (pivotSplit S ((pivotSplit S).symm (u, w))).2 ⟨i, hi⟩ = _
  rw [Equiv.apply_symm_apply]

theorem slot_mem (S : Reveal ι k) (i : Fin k) : slot S i ∈ S.val :=
  Finset.orderEmbOfFin_mem S.val S.prop i

theorem exists_slot (S : Reveal ι k) {i : ι} (hi : i ∈ S.val) : ∃ j, slot S j = i := by
  have h := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i).mpr hi
  exact h

theorem revealEval_pivot (S : Reveal ι k) (f : (ι → R) → ℝ) (φ : ℝ → ℝ) :
    revealEval S.val f φ = 𝔼 u, φ (profileAt (pivotSplit S) f u) := by
  have hp (x : (ι → R)) : posterior S.val f x = profileAt (pivotSplit S) f (pivotSplit S x).1 := by
    apply expect_congr rfl
    intro w _
    congr 1
    apply (nativeSplit S.val).injective
    simp [pivotSplit]
    funext i
    change x i = x ((Set.powersetCard.orderIsoOfFin S) ((Set.powersetCard.orderIsoOfFin S).symm i))
    simp
  unfold revealEval
  rw [Fintype.expect_equiv (pivotSplit S) _ (fun uw => φ (profileAt (pivotSplit S) f uw.1))
    (fun x => congrArg φ (hp x))]
  rw [← univ_product_univ, expect_product]
  simp

theorem pivot_symm_add (J : Reveal ι k) (u : (Fin k → R)) (w : Rest R J.val) :
    (pivotSplit J).symm (u, w) = (pivotSplit J).symm (u, 0) + (pivotSplit J).symm (0, w) := by
  funext i
  by_cases hi : i ∈ J.val
  · obtain ⟨j, rfl⟩ := exists_slot J hi
    simp [pivotSplit_symm_slot]
  · simp [pivotSplit_symm_out J _ _ hi]

theorem pivot_vector (J : Reveal ι k) (u : (Fin k → R)) :
    (pivotSplit J).symm (u, 0) = ∑ i, u i • Pi.single (slot J i) (1 : R) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases hi : i ∈ J.val
  · obtain ⟨j, rfl⟩ := exists_slot J hi
    rw [pivotSplit_symm_slot, Finset.sum_eq_single j]
    · simp
    · intro l _ h
      have hn : slot J j ≠ slot J l := fun e => h ((slot J).injective e).symm
      simp [hn]
    · simp
  · rw [pivotSplit_symm_out J u 0 hi]
    simp only [Pi.zero_apply]
    symm
    apply sum_eq_zero
    intro j _
    have hn : i ≠ slot J j := fun e => hi (e.symm ▸ slot_mem J j)
    simp [hn]

theorem pivot_affine_row (A : Matrix ι ι R) (b : (ι → R))
    (S J : Reveal ι k) (u : (Fin k → R)) (w : Rest R J.val) :
    (pivotSplit S (affineMap A b ((pivotSplit J).symm (u, w)))).1 =
      minor A S J *ᵥ u + (pivotSplit S (affineMap A b ((pivotSplit J).symm (0, w)))).1 := by
  funext i
  simp only [pivotSplit_fst, Pi.add_apply]
  rw [pivot_symm_add J u w, affineMap, mulVec_add]
  simp only [Pi.add_apply]
  rw [add_assoc]
  congr 1
  rw [pivot_vector J u]
  change (A.mulVecLin (∑ j, u j • Pi.single (slot J j) (1 : R))) (slot S i) = _
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  simp [minor, Matrix.mulVec, dotProduct, mul_comm]

theorem pivot_update (J : Reveal ι k) (u : Fin k → R) (w : Rest R J.val)
    (i : Fin k) (a : R) :
    (pivotSplit J).symm (Function.update u i a, w) =
      Function.update ((pivotSplit J).symm (u,w)) (slot J i) a := by
  funext j
  by_cases hj : j ∈ J.val
  · obtain ⟨l, rfl⟩ := exists_slot J hj
    by_cases hli : l = i
    · subst l; simp [pivotSplit_symm_slot]
    · have hn : slot J l ≠ slot J i := fun h => hli ((slot J).injective h)
      simp [pivotSplit_symm_slot, Function.update_of_ne, hli, hn]
  · have hn : j ≠ slot J i := fun h => hj (h.symm ▸ slot_mem J i)
    simp [pivotSplit_symm_out J _ _ hj, Function.update_of_ne, hn]

def shiftProd (d : ω → (Fin k → R)) : (Fin k → R) × ω ≃ (Fin k → R) × ω where
  toFun p := (p.1 - d p.2, p.2)
  invFun p := (p.1 + d p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def fibers (J : Reveal ι k) (f : (ι → R) → ℝ) (u : Fin k → R) (w : Rest R J.val) : ℝ :=
  f ((pivotSplit J).symm (u,w))

noncomputable def shiftFor (A : Matrix ι ι R) (b : ι → R) (S J : Reveal ι k)
    (w : Rest R J.val) : Fin k → R :=
  (minor A S J)⁻¹ *ᵥ (-(pivotSplit S (affineMap A b ((pivotSplit J).symm (0,w)))).1)

theorem fibers_monotone (J : Reveal ι k) (f : (ι → R) → ℝ) (ord : ι → LinearOrder R)
    (hf : OrderedCoordinates ord f) (w : Rest R J.val) :
    OrderedCoordinates (fun i => ord (slot J i)) (fun u => fibers J f u w) := by
  intro i u a a' ha
  change fibers J f (Function.update u i a) w ≤ fibers J f (Function.update u i a') w
  simp only [fibers, pivot_update]
  exact hf (slot J i) ((pivotSplit J).symm (u, w)) ha

theorem profileAt_fibers (J : Reveal ι k) (f : (ι → R) → ℝ) (u : Fin k → R) :
    profileAt (pivotSplit J) f u = shiftedProfile (fibers J f) 0 u := by
  simp [profileAt, shiftedProfile, fibers]

theorem relabel_profile (A : Matrix ι ι R) (b : ι → R) (hA : IsUnit A.det)
    (S J : Reveal ι k) (hp : IsUnit (minor A S J).det) (g : (ι → R) → ℝ)
    (u : Fin k → R) :
    profileAt (pivotSplit S) g (affineBijection (minor A S J) 0 hp u) =
      shiftedProfile (fibers J (g ∘ affineMap A b)) (shiftFor A b S J) u := by
  let f := g ∘ affineMap A b
  let P := minor A S J
  let c (w : Rest R J.val) := (pivotSplit S (affineMap A b ((pivotSplit J).symm (0,w)))).1
  let d := shiftFor A b S J
  let E := (pivotSplit J).trans (shiftProd d)
  let W := affineBijection P 0 hp
  let E' := E.trans (Equiv.prodCongr W (Equiv.refl _))
  let D := (affineBijection A b hA).trans (pivotSplit S)
  have he (x : (ι → R)) : (E' x).1 = (D x).1 := by
    let u := (pivotSplit J x).1
    let w := (pivotSplit J x).2
    have hx : (pivotSplit J).symm (u, w) = x := (pivotSplit J).symm_apply_apply x
    have hrow := pivot_affine_row A b S J u w
    rw [hx] at hrow
    change affineMap P 0 (u - d w) = (pivotSplit S (affineMap A b x)).1
    rw [hrow]
    change P *ᵥ (u - P⁻¹ *ᵥ (-c w)) + 0 = P *ᵥ u + c w
    rw [add_zero, mulVec_sub, matrix_inverse_cancel P hp, sub_neg_eq_add]
  have hE (u : (Fin k → R)) : profileAt E' f (W u) = shiftedProfile (fibers J f) d u := by
    apply expect_congr rfl
    intro w _
    change f (E.symm (W.symm (W u), w)) = _
    rw [W.symm_apply_apply]
    rfl
  have hD (u : (Fin k → R)) : profileAt D f u = profileAt (pivotSplit S) g u := by
    apply expect_congr rfl
    intro w _
    change g ((affineBijection A b hA) ((affineBijection A b hA).symm ((pivotSplit S).symm (u, w)))) = _
    rw [Equiv.apply_symm_apply]
  rw [← hD, ← profileAt_congr E' D he]
  exact hE u

/-- Finite-alphabet convex-order comparison for one affine observation with an invertible pivot minor. -/
theorem reveal_comparison (A : Matrix ι ι R) (b : ι → R) (hA : IsUnit A.det)
    (S J : Reveal ι k) (hp : IsUnit (minor A S J).det)
    (ord : ι → LinearOrder R) (g : (ι → R) → ℝ) (hf : OrderedCoordinates ord (g ∘ affineMap A b))
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    revealEval S.val g φ ≤ revealEval J.val (g ∘ affineMap A b) φ := by
  rw [revealEval_pivot, revealEval_pivot]
  have hh := finite_profile_rearrange _ _ (fibers_monotone J _ ord hf) (shiftFor A b S J) φ hφ
  simp_rw [← profileAt_fibers, ← relabel_profile A b hA S J hp] at hh
  rw [Fintype.expect_equiv (affineBijection (minor A S J) 0 hp) _
    (fun u => φ (profileAt (pivotSplit S) g u)) (fun _ => rfl)] at hh
  exact hh

noncomputable def revealBilinear (S : Finset ι) (f h : (ι → R) → ℝ) : ℝ :=
  𝔼 x, posterior S f x * posterior S h x

theorem revealBilinear_pivot (S : Reveal ι k) (f h : (ι → R) → ℝ) :
    revealBilinear S.val f h =
      𝔼 u, profileAt (pivotSplit S) f u * profileAt (pivotSplit S) h u := by
  have hp (g : (ι → R) → ℝ) (x : ι → R) :
      posterior S.val g x = profileAt (pivotSplit S) g (pivotSplit S x).1 := by
    apply expect_congr rfl
    intro w _
    congr 1
    apply (nativeSplit S.val).injective
    simp [pivotSplit]
    funext i
    change x i = x ((Set.powersetCard.orderIsoOfFin S) ((Set.powersetCard.orderIsoOfFin S).symm i))
    simp
  unfold revealBilinear
  simp_rw [hp]
  rw [Fintype.expect_equiv (pivotSplit S) _
    (fun uw => profileAt (pivotSplit S) f uw.1 * profileAt (pivotSplit S) h uw.1) (fun _ => rfl)]
  rw [← univ_product_univ, expect_product]
  simp

/-- Bilinear comparison with the same pivot minor for both functions. -/
theorem reveal_bilinear (A : Matrix ι ι R) (b : ι → R) (hA : IsUnit A.det)
    (S J : Reveal ι k) (hp : IsUnit (minor A S J).det)
    (ord : ι → LinearOrder R) (g h : (ι → R) → ℝ)
    (hg : OrderedCoordinates ord (g ∘ affineMap A b))
    (hh : OrderedCoordinates ord (h ∘ affineMap A b)) :
    revealBilinear S.val g h ≤ revealBilinear J.val (g ∘ affineMap A b) (h ∘ affineMap A b) := by
  rw [revealBilinear_pivot, revealBilinear_pivot]
  have hcmp := finite_profile_bilinear _ _ _ (fibers_monotone J _ ord hg)
    (fibers_monotone J _ ord hh) (shiftFor A b S J)
  simp_rw [← profileAt_fibers, ← relabel_profile A b hA S J hp] at hcmp
  rw [Fintype.expect_equiv (affineBijection (minor A S J) 0 hp) _
    (fun u => profileAt (pivotSplit S) g u * profileAt (pivotSplit S) h u) (fun _ => rfl)] at hcmp
  exact hcmp

/-- The compound matching over the residue field lifts to unit minors in a local ring. -/
theorem local_reveal_matching [IsLocalRing R] (A : Matrix ι ι R) (hA : IsUnit A.det)
    (k : ℕ) : ∃ e : Equiv.Perm (Reveal ι k), ∀ S, IsUnit (minor A S (e S)).det := by
  let r := IsLocalRing.residue R
  have hres : (A.map r).det ≠ 0 := by
    change (r.mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit A.det).mpr hA
  obtain ⟨e, he⟩ := reveal_matching (A.map r) hres k
  refine ⟨e, fun S => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  change r (minor A S (e S)).det ≠ 0
  rw [RingHom.map_det]
  exact he S

/-- The fixed-size convex-order comparison over a finite commutative local ring. -/
theorem local_averaged_reveal [IsLocalRing R] (A : Matrix ι ι R) (b : ι → R)
    (hA : IsUnit A.det) (ord : ι → LinearOrder R) (g : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord (g ∘ affineMap A b))
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) (k : ℕ) :
    (𝔼 S : Reveal ι k, revealEval S.val g φ) ≤
      𝔼 J : Reveal ι k, revealEval J.val (g ∘ affineMap A b) φ := by
  obtain ⟨e, he⟩ := local_reveal_matching A hA k
  rw [← Fintype.expect_equiv e _ (fun J => revealEval J.val (g ∘ affineMap A b) φ) (fun _ => rfl)]
  exact expect_le_expect (fun S _ => reveal_comparison A b hA S (e S) (he S) ord g hf φ hφ)

theorem local_averaged_bilinear [IsLocalRing R] (A : Matrix ι ι R) (b : ι → R)
    (hA : IsUnit A.det) (ord : ι → LinearOrder R) (g h : (ι → R) → ℝ)
    (hg : OrderedCoordinates ord (g ∘ affineMap A b))
    (hh : OrderedCoordinates ord (h ∘ affineMap A b)) (k : ℕ) :
    (𝔼 S : Reveal ι k, revealBilinear S.val g h) ≤
      𝔼 J : Reveal ι k, revealBilinear J.val (g ∘ affineMap A b) (h ∘ affineMap A b) := by
  obtain ⟨e, he⟩ := local_reveal_matching A hA k
  rw [← Fintype.expect_equiv e _
    (fun J => revealBilinear J.val (g ∘ affineMap A b) (h ∘ affineMap A b)) (fun _ => rfl)]
  exact expect_le_expect (fun S _ => reveal_bilinear A b hA S (e S) (he S) ord g h hg hh)

#print axioms reveal_comparison
#print axioms local_averaged_reveal
#print axioms local_averaged_bilinear

end Ordered
end Affine.FiniteAlphabet



