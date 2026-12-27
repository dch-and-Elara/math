import Tower.CompareCurve
import Mathlib.FieldTheory.Galois.Abelian

open NumberField
namespace Seven.Tower.NormReview
open Primes Primes.Data Jacobian Compare RationalSites Seven.Characters Seven.Tower.Norm
noncomputable section
attribute [local instance] Primes.Data.normNumberField Primes.Data.normGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Use one actual completion for each finite or infinite place of the field. -/
def completions (E : IntermediateField ℚ L) [NumberField E] : CompletionFamily E where
  F | .inl w => w.Completion
    | .inr w => w.maximalIdeal.adicCompletion E
  field w := by cases w <;> exact inferInstance
  algebra w := by cases w <;> exact inferInstance
  infiniteIso _ := ⟨AlgEquiv.refl⟩
  finiteIso _ := ⟨AlgEquiv.refl⟩

private def completionIncl (E : IntermediateField ℚ L) [NumberField E] (w : PlacesOf E) :
    L →ₐ[E] AlgebraicClosure ((completions E).F w) := IsAlgClosed.lift

private def baseAut (E : IntermediateField ℚ L) [NumberField E] (w : PlacesOf E)
    (g : Gal(AlgebraicClosure ((completions E).F w) / (completions E).F w)) :
    AlgebraicClosure ((completions E).F w) →ₐ[E] AlgebraicClosure ((completions E).F w) where
  __ := g.toRingEquiv.toRingHom
  commutes' x := by
    let _ : IsScalarTower E ((completions E).F w) (AlgebraicClosure ((completions E).F w)) := by
      cases w <;> infer_instance
    rw [IsScalarTower.algebraMap_apply E ((completions E).F w)]
    exact g.commutes _

private def restrictVia {K E H : Type} [Field K] [Field E] [Field H]
    [Algebra K E] [Algebra K H] [Normal K E] (i : E →ₐ[K] H) (g : H →ₐ[K] H) : Gal(E/K) :=
  let _ : Algebra E H := i.toAlgebra
  g.restrictNormal' E

private theorem restrictVia_commutes {K E H : Type} [Field K] [Field E] [Field H]
    [Algebra K E] [Algebra K H] [Normal K E] (i : E →ₐ[K] H) (g : H →ₐ[K] H) (x : E) :
    i (restrictVia i g x) = g (i x) := by
  let _ : Algebra E H := i.toAlgebra
  exact AlgHom.restrictNormal_commutes g E x

private def completionAut (E : IntermediateField ℚ L) [NumberField E] (w : PlacesOf E)
    (g : Gal(AlgebraicClosure ((completions E).F w) / (completions E).F w)) : Gal(L/E) :=
  restrictVia (completionIncl E w) (baseAut E w g)

private theorem completionAut_commutes (E : IntermediateField ℚ L) [NumberField E]
    (w : PlacesOf E) (g : Gal(AlgebraicClosure ((completions E).F w) / (completions E).F w)) (x : L) :
    completionIncl E w (completionAut E w g x) = g (completionIncl E w x) := by
  exact restrictVia_commutes (completionIncl E w) (baseAut E w g) x

private def restrictToField (E : IntermediateField ℚ L) [NumberField E] (w : PlacesOf E)
    (g : Gal(AlgebraicClosure ((completions E).F w) / (completions E).F w)) : E.fixingSubgroup :=
  ⟨(completionAut E w g).restrictScalars ℚ, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    (fun x hx => (completionAut E w g).commutes ⟨x,hx⟩)⟩

def fieldPresentation (E : IntermediateField ℚ L) [NumberField E] : Presentation E.fixingSubgroup where
  abs := E.fixingSubgroup.subtype
  embedding := Topology.IsEmbedding.subtypeVal
  V := PlacesOf E
  F := (completions E).F
  incl w := (completionIncl E w).toRingHom
  res w := {
    toFun := restrictToField E w
    map_one' := by
      apply Subtype.ext
      ext x
      apply (completionIncl E w).injective
      exact completionAut_commutes E w 1 x
    map_mul' g h := by
      apply Subtype.ext
      ext x
      apply (completionIncl E w).injective
      change completionIncl E w (completionAut E w (g*h) x) =
        completionIncl E w (completionAut E w g (completionAut E w h x))
      rw [completionAut_commutes, completionAut_commutes, completionAut_commutes, AlgEquiv.mul_apply] }
  commutes w g x := completionAut_commutes E w g x

private theorem completion_extends (E : IntermediateField ℚ L) [NumberField E] :
    Extends E (completions E) (fieldPresentation E).incl :=
  fun w x => (completionIncl E w).commutes x

section Comparison
variable {n : ℕ} (Q : Jacobian.Quot n)
  {E : IntermediateField ℚ L} [NumberField E] [IsGalois ℚ E]
  (fixed : ∀ g : Absolute, Q.π g = 0 ↔ g ∈ E.fixingSubgroup)

private def globalGroup : Q.H ≃* E.fixingSubgroup where
  toFun g := ⟨g.val,(fixed _).mp g.property⟩
  invFun g := ⟨g.val,(fixed _).mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def globalIso : GlobalIso Q.onField ((fieldPresentation E).coeff 1) where
  grp := globalGroup Q fixed
  continuous := continuous_subtypeVal.subtype_mk _
  continuous_inv := continuous_subtypeVal.subtype_mk _
  coeff := AddEquiv.refl _
  equivariant g x := by
    change geometric.act g.val x = signed 1 g.val x
    simp [signed,Coeff.signedAct,character_one,geometric]

omit [IsGalois ℚ E] in
private theorem test {v : Place} {i : Cube n} {w : PlacesOf E}
    (m : FieldMatch E (Jacobian.incl v).toRingHom ((fieldPresentation E).incl w)
      (fun g => rational.res v g) (Q.lift i))
    {z : Q.H → Pic L} (hz : Crossed Q.onField z) :
    LocalTest Q.onField (v,i) z ↔ LocalTest ((fieldPresentation E).coeff 1) w ((globalIso Q fixed).push z) := by
  let s := (globalGroup Q fixed).symm m.adjust
  let gmap : (fieldPresentation E).sites.Gv w ≃ Q.trivialAt v :=
    m.aut.trans (Equiv.subtypeEquivRight fun g => (fixed (rational.res v g)).symm)
  refine (globalIso Q fixed).test_conj (v := (v,i)) (w := w) hz s gmap (m.picEquiv 1) ?_ ?_ ?_ ?_
  · intro g
    apply Subtype.ext
    exact m.restriction (fun t => ((fieldPresentation E).res w t).val)
      (Jacobian.commutes v) ((fieldPresentation E).commutes w) g
  · intro x
    change m.picEquiv 1 (send (Jacobian.incl v).toRingHom
      (geometric.act (Q.lift i)⁻¹ (geometric.act m.adjust.val x))) =
      send ((fieldPresentation E).incl w) x
    have h := m.pic_embed 1 x
    simpa only [signed,Coeff.signedAct,character_one,Bool.false_eq_true,ite_false,geometric] using h
  · intro g x
    change m.picEquiv 1 (send (m.aut g).val.toRingEquiv.toRingHom x) =
      localSigned 1 (fun t => ((fieldPresentation E).res w t).val) g (m.picEquiv 1 x)
    have h := m.pic_act 1 (fun t => ((fieldPresentation E).res w t).val)
      (Jacobian.commutes v) ((fieldPresentation E).commutes w) g x
    simpa only [localSigned,Coeff.signedAct,character_one,Bool.false_eq_true,ite_false] using h
  · intro g x
    change geometric.embed v (geometric.act (Q.lift i)⁻¹
      (geometric.act (Q.lift i * rational.res v g.val * (Q.lift i)⁻¹) x)) = _
    rw [← Jacobian.action,show (Q.lift i)⁻¹ * (Q.lift i * rational.res v g.val * (Q.lift i)⁻¹) =
      rational.res v g.val * (Q.lift i)⁻¹ by group,Jacobian.action,embed_equivariant]
    rfl

private theorem all_tests (abs : RationalCompletions) (z : Q.H → Pic L) (hz : Crossed Q.onField z) :
    (∀ v, LocalTest Q.onField v z) ↔
    (∀ w, LocalTest ((fieldPresentation E).coeff 1) w ((globalIso Q fixed).push z)) := by
  obtain ⟨out,back⟩ := abs E (completions E) _ (completion_extends E)
  constructor
  · intro h w
    obtain ⟨v,a,⟨m⟩⟩ := back w
    have hfix : Q.lift (Q.π a) * a⁻¹ ∈ E.fixingSubgroup :=
      (fixed _).mp (by rw [Q.mul,Q.proj,Q.inv,cube_add_self])
    exact (test Q fixed (m.changeLift _ hfix) hz).mp (h (v,Q.π a))
  · rintro h ⟨v,i⟩
    obtain ⟨w,⟨m⟩⟩ := out v (Q.lift i)
    exact (test Q fixed m hz).mpr (h w)

def fieldClasses (abs : RationalCompletions) : Q.onField.Classes ≃+ ((fieldPresentation E).coeff 1).Classes :=
  (globalIso Q fixed).classes (all_tests Q fixed abs)

theorem fieldClasses_representative (abs : RationalCompletions) (x : Q.onField.cycles) :
    ∃ z : ((fieldPresentation E).coeff 1).cycles,
      (∀ (g : Q.H) (t : E.fixingSubgroup), g.val = t.val → x.val g = z.val t) ∧
      fieldClasses Q fixed abs (Q.onField.cls x) = ((fieldPresentation E).coeff 1).cls z := by
  let z := (globalIso Q fixed).onCycles (fun y hy => (all_tests Q fixed abs y hy).mp) x
  refine ⟨z,fun g t hg => ?_,rfl⟩
  change x.val g = x.val ((globalGroup Q fixed).symm t)
  exact congrArg x.val (Subtype.ext hg)

theorem fieldClasses_inverse_representative (abs : RationalCompletions)
    (z : ((fieldPresentation E).coeff 1).cycles) :
    ∃ x : Q.onField.cycles,
      (∀ (g : Q.H) (t : E.fixingSubgroup), g.val = t.val → x.val g = z.val t) ∧
      (fieldClasses Q fixed abs).symm (((fieldPresentation E).coeff 1).cls z) = Q.onField.cls x := by
  let e := globalIso Q fixed
  let x := e.symm.onCycles (fun y hy hl => (all_tests Q fixed abs _ (e.symm.push_crossed hy)).mpr (by
    rwa [e.push_symm])) z
  refine ⟨x,fun g t hg => ?_,?_⟩
  · change z.val ((globalGroup Q fixed) g) = z.val t
    exact congrArg z.val (Subtype.ext hg)
  · apply (fieldClasses Q fixed abs).injective
    rw [AddEquiv.apply_symm_apply]
    change ((fieldPresentation E).coeff 1).cls z = ((fieldPresentation E).coeff 1).cls _
    exact congrArg ((fieldPresentation E).coeff 1).cls (Subtype.ext (e.push_symm z.val).symm)

end Comparison
end
#print axioms fieldPresentation
#print axioms fieldClasses_representative
end Seven.Tower.NormReview
