import Tower.RationalExact
import Tower.DualIndependence

namespace Seven.Tower.Dual
open Seven.Descent.Global Seven.Tower.Pairing
noncomputable section

variable {A B P : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup P]
  {r : ℕ} (J : RationalExact A r)

/-- The rational Kummer coordinate, before quotienting by rational points. -/
def push (e : J.H ≃+ Additive (Sq E)) : Additive (Sq E) →+ J.G :=
  J.δ.comp e.symm.toAddMonoidHom

def inc : A →+ J.G := (LocalGlobal.primary J.loc).subtype.comp J.identify.symm.toAddMonoidHom

lemma point_size (hr : r = 0) : Nat.card J.δ.ker = 2 := by
  rw [← J.ex,← AddSubgroup.index_ker,J.pt,LocalGlobal.point_index r J.e J.tors,hr]
  rfl

lemma push_ne_zero (e : J.H ≃+ Additive (Sq E)) (hr : r = 0)
    {d : ℚ} (hd : d ≠ 0)
    (hw : push J e (Additive.ofMul (cl (point d))) = 0)
    (t : Sq E) (ht : outside d t) : push J e (Additive.ofMul t) ≠ 0 := by
  intro hv
  let w := Additive.ofMul (cl (point d))
  have hw' : w ≠ 0 := fun h => nonsquare _ (branch d hd) (congrArg Additive.toMul h)
  let w' : J.δ.ker := ⟨e.symm w,hw⟩
  have ne : w' ≠ 0 := by
    intro h
    have h' : e.symm w = 0 := congrArg Subtype.val h
    exact hw' (e.symm.injective (h'.trans (map_zero _).symm))
  let pair : Bool → J.δ.ker := fun b => if b then w' else 0
  have inj : Function.Injective pair := by
    intro u v h
    cases u <;> cases v <;> simp [pair,ne,Ne.symm ne] at h ⊢
  let _ : Finite J.δ.ker := Nat.finite_of_card_ne_zero ((point_size J hr).trans_ne (by decide))
  have sur := ((Nat.bijective_iff_injective_and_card pair).mpr
    ⟨inj,by rw [point_size J hr,Nat.card_eq_fintype_card];rfl⟩).2
  obtain ⟨b,h⟩ := sur ⟨e.symm (Additive.ofMul t),hv⟩
  cases b
  · have h' : e.symm (Additive.ofMul t) = 0 := congrArg Subtype.val h.symm
    exact ht.1 (congrArg Additive.toMul (e.symm.injective (h'.trans (map_zero _).symm)))
  · have h' : e.symm (Additive.ofMul t) = e.symm w := congrArg Subtype.val h.symm
    exact ht.2 (congrArg Additive.toMul (e.symm.injective h'))

theorem labelled (e : J.H ≃+ Additive (Sq E)) (hr : r = 0)
    (s : PairSeed) (c : Bool) (hd : s.twist ≠ 0)
    (hw : push J e (Additive.ofMul (cl (point (-s.twist)))) = 0)
    (C : Plane.Cross B P) (g : B →+ A)
    (h1 : inc J (g C.x) = push J e (Additive.ofMul (cl (x c s))))
    (h2 : inc J (g C.y) = push J e (Additive.ofMul (cl (y c s)))) :
    g C.x ≠ 0 ∧ g C.y ≠ 0 ∧ g (C.x+C.y) ≠ 0 := by
  obtain ⟨hx,hy,hz⟩ := images c s (neg_ne_zero.mpr hd)
  refine ⟨fun h => push_ne_zero J e hr (neg_ne_zero.mpr hd) hw _ hx (by rw [← h1,h,map_zero]),
    fun h => push_ne_zero J e hr (neg_ne_zero.mpr hd) hw _ hy (by rw [← h2,h,map_zero]),?_⟩
  intro h
  apply push_ne_zero J e hr (neg_ne_zero.mpr hd) hw _ hz
  change push J e (Additive.ofMul (cl (x c s)) + Additive.ofMul (cl (y c s))) = _
  rw [map_add,← h1,← h2,← map_add,← map_add,h,map_zero]

end
#print axioms labelled
end Seven.Tower.Dual
