import Tower.CompareTransport

namespace Seven.Tower.Compare
open Seven.Tower.Norm Seven.Characters
noncomputable section

structure CoordinateIso {S : Sites} (C A : Coeff S) where
  global : C.M ≃+ A.M
  localEquiv : ∀ v, C.L v ≃+ A.L v
  act : ∀ g x, global (C.act g x) = A.act g (global x)
  localAct : ∀ v g x, localEquiv v (C.localAct v g x) = A.localAct v g (localEquiv v x)
  embed : ∀ v x, localEquiv v (C.embed v x) = A.embed v (global x)

namespace CoordinateIso
variable {S : Sites} {C A : Coeff S} (e : CoordinateIso C A)

def globalIso : GlobalIso C A :=
  ⟨MulEquiv.refl _,continuous_id,continuous_id,e.global,e.act⟩

def classes : C.Classes ≃+ A.Classes :=
  e.globalIso.classes (fun z _ => by
    have h (v : S.V) : LocalTest C v z ↔ LocalTest A v (e.globalIso.push z) := by
      constructor
      · rintro ⟨a,ha⟩
        refine ⟨e.localEquiv v a,fun g => ?_⟩
        change A.embed v (e.global (z (S.res v g))) = _
        rw [← e.embed,ha,map_sub,e.localAct]
      · rintro ⟨a,ha⟩
        refine ⟨(e.localEquiv v).symm a,fun g => ?_⟩
        apply (e.localEquiv v).injective
        rw [e.embed,map_sub,e.localAct,AddEquiv.apply_symm_apply]
        exact ha g
    exact ⟨fun l v => (h v).mp (l v),fun l v => (h v).mpr (l v)⟩)

abbrev points := e.globalIso.points

end CoordinateIso

def evalEmpty (M : Type) [AddCommGroup M] : (Cube 0 → M) ≃+ M where
  toFun x := x 0
  invFun x _ := x
  left_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)
  right_inv _ := rfl
  map_add' _ _ := rfl

def emptyCoordinates {S : Sites} (C : Coeff S) (π : S.G → Cube 0) :
    CoordinateIso (C.weil π) C where
  global := evalEmpty _
  localEquiv _ := evalEmpty _
  act g x := congrArg (fun i => C.act g (x i)) (Subsingleton.elim _ _)
  localAct v g x := congrArg (fun i => C.localAct v g (x i)) (Subsingleton.elim _ _)
  embed _ _ := rfl

def stepVector (b : Bool) : Cube 1 := if b then 1 else 0

theorem stepVector_add (b c : Bool) : stepVector (b ^^ c) = stepVector b + stepVector c := by
  cases b <;> cases c <;> simp [stepVector,cube_add_self]

theorem cube_one_cases (i : Cube 1) : i = 0 ∨ i = 1 := by
  have h : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases h (i 0) with h | h
  · left
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    exact h
  · right
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    exact h

theorem cube_one_ne_zero : (1 : Cube 1) ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 0 : (1 : Bit) = 0)

theorem stepVector_eq_zero (b : Bool) : stepVector b = 0 ↔ b = false := by
  cases b <;> simp [stepVector]

def evalPair (M : Type) [AddCommGroup M] : (Cube 1 → M) ≃+ M × M where
  toFun x := (x 0,x 1)
  invFun x i := if i = 0 then x.1 else x.2
  left_inv x := by
    funext i
    rcases cube_one_cases i with rfl | rfl <;> simp
  right_inv x := by simp
  map_add' _ _ := rfl

private theorem evalPair_translate {M : Type} [AddCommGroup M]
    (f : M →+ M) (b : Bool) (x : Cube 1 → M) :
    evalPair M (Coeff.translate f (stepVector b) x) = Coeff.pairAct f b (evalPair M x) := by
  change (f (x (0 + stepVector b)),f (x (1 + stepVector b))) = _
  cases b
  · simp only [stepVector,Bool.false_eq_true,ite_false,add_zero,Coeff.pairAct]
    rfl
  · simp only [stepVector,ite_true,zero_add,cube_add_self,Coeff.pairAct]
    rfl

def pairCoordinates {S : Sites} (C : Coeff S) (χ : S.G → Bool) :
    CoordinateIso (C.weil (fun g => stepVector (χ g))) (C.induced χ) where
  global := evalPair _
  localEquiv _ := evalPair _
  act g x := evalPair_translate (C.act g) (χ g) x
  localAct v g x := evalPair_translate (C.localAct v g) (χ (S.res v g)) x
  embed v x := by
    change (C.embed v (x (0+0)), C.embed v (x (1+0))) = (C.embed v (x 0),C.embed v (x 1))
    rw [add_zero,add_zero]

end
end Seven.Tower.Compare
