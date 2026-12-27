import Tower.NormRational
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

namespace Seven.Tower.Ambient
noncomputable section

variable {A T : Type} [AddCommGroup A] [AddCommGroup T]

def twoCongr {n : ℕ} (e : A ≃+ (Fin n → ℤ) × T) : Two A ≃ Two T where
  toFun a := ⟨(e a.val).2,by
    have h := congrArg e a.property
    rw [map_nsmul,map_zero] at h
    exact congrArg Prod.snd h⟩
  invFun t := ⟨e.symm (0,t.val),by
    rw [← map_nsmul,Prod.smul_mk,smul_zero,t.property]; exact map_zero _⟩
  left_inv a := by
    apply Subtype.ext
    apply e.injective
    change e (e.symm (0,(e a.val).2)) = _
    rw [e.apply_symm_apply]
    refine Prod.ext ?_ rfl
    funext i
    have h := congrArg e a.property
    rw [map_nsmul,map_zero] at h
    have u : (2:ℕ) • (e a.val).1 i = 0 := congrFun (congrArg Prod.fst h) i
    simp only [two_smul] at u
    change (0:ℤ) = _
    omega
  right_inv t := by
    apply Subtype.ext
    exact congrArg Prod.snd (e.apply_symm_apply (0,t.val))

lemma decomposed (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T),
      Nonempty (A ≃+ (Fin (Module.finrank ℤ A) → ℤ) × T) := by
  classical
  let _ := (Module.Finite.iff_addGroup_fg (G:=A)).mp inferInstance
  obtain ⟨n,ι,_,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let T := (i : ι) → ZMod (p i ^ e i)
  let _ : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let _ : Finite T := inferInstanceAs (Finite ((i : ι) → ZMod (p i ^ e i)))
  let g : A ≃+ (Fin n → ℤ) × T :=
    f.trans (Finsupp.addEquivFunOnFinite.prodCongr (DirectSum.addEquivProd _))
  have ht : Module.IsTorsion ℤ T :=
    isAddTorsion_iff_isTorsion_int.mp (fun _ => isOfFinAddOrder_of_finite _)
  refine ⟨T,inferInstance,inferInstance,?_⟩
  have hr : Module.finrank ℤ A = n := by
    let l := LinearMap.fst ℤ (Fin n → ℤ) T
    have hu : Function.Surjective l := fun y => ⟨(y,0),rfl⟩
    have hk : l.ker ≤ Submodule.torsion ℤ ((Fin n → ℤ) × T) := by
      rintro ⟨y,t⟩ hy
      have eq : y = 0 := hy
      obtain ⟨c,hc⟩ := @ht t
      exact ⟨c,Prod.ext (show c • y = 0 by rw [eq,smul_zero]) hc⟩
    rw [g.toIntLinearEquiv.finrank_eq,← finrank_quotient_eq_of_le_torsion hk,
      (LinearMap.quotKerEquivOfSurjective l hu).finrank_eq,Module.finrank_pi]
    simp
  rw [hr]
  exact ⟨g⟩

end
#print axioms decomposed
end Seven.Tower.Ambient
