import Article.Influence

/-! Remove an actual input bit, including its Walsh mask. The remaining
cube is again a product of the other fair bits. -/
namespace ReadOnce
noncomputable section
set_option maxHeartbeats 830000
variable {A B C : Cube} {i : A.I}

def symbol (a b : Bool) : ℝ := if a && b then -1 else 1

structure Cut (A : Cube) (i : A.I) (B : Cube) where
  iso : Bool × B.X ≃ A.X
  dc : iso (false,B.empty) = A.empty
  set : ∀ (b c : Bool) (x : B.X), A.fix i b (iso (c,x)) = iso (b,x)
  walsh : ∀ (b c : Bool) (s x : B.X),
    A.char (iso (b,s)) (iso (c,x)) = symbol b c * B.char s x

namespace Cut
variable (p : Cut A i B)

def leaf (i : Cube.bit.I) : Cut Cube.bit i Cube.single where
  iso := ⟨fun x => x.1,fun x => (x,()),fun _ => rfl,fun _ => rfl⟩
  dc := rfl
  set _ _ _ := rfl
  walsh _ _ _ _ := (mul_one _).symm

def left (C : Cube) : Cut (A.prod C) (Sum.inl i) (B.prod C) where
  iso := (Equiv.prodAssoc Bool B.X C.X).symm.trans (Equiv.prodCongr p.iso (Equiv.refl _))
  dc := Prod.ext p.dc rfl
  set b c x := Prod.ext (p.set b c x.1) rfl
  walsh a b s x := by
    change A.char (p.iso (a,s.1)) (p.iso (b,x.1)) * C.char s.2 x.2 =
      symbol a b * (B.char s.1 x.1 * C.char s.2 x.2)
    rw [p.walsh,mul_assoc]

def right (C : Cube) : Cut (C.prod A) (Sum.inr i) (C.prod B) where
  iso :=
    { toFun := fun x => (x.2.1,p.iso (x.1,x.2.2))
      invFun := fun y => ((p.iso.symm y.2).1,y.1,(p.iso.symm y.2).2)
      left_inv := by rintro ⟨a,s,x⟩;simp
      right_inv := by rintro ⟨s,x⟩;simp;rfl }
  dc := Prod.ext rfl p.dc
  set b c x := Prod.ext rfl (p.set b c x.2)
  walsh a b s x := by
    change C.char s.1 x.1 * A.char (p.iso (a,s.2)) (p.iso (b,x.2)) =
      symbol a b * (C.char s.1 x.1 * B.char s.2 x.2)
    rw [p.walsh,mul_left_comm]

def slice (f : Func A) (b : Bool) : Func B := fun x => f (p.iso (b,x))

theorem exists_cut {f : Func A} (h : Read f) (i : A.I) :
    ∃ B : Cube, ∃ p : Cut A i B, ∀ b, Read (p.slice f b) := by
  induction h with
  | zero => exact Empty.elim (show Empty from i)
  | zeroBit => exact ⟨_,leaf i,fun _ => .zero⟩
  | leaf =>
    refine ⟨_,leaf i,?_⟩
    rintro (_|_)
    · exact Read.zero
    change Read (A:=Cube.single) (fun _ => 1)
    convert Read.zero.flip using 1
    funext x;simp [neg]
  | flip _ ih =>
    obtain ⟨B,p,hp⟩ := ih i
    exact ⟨B,p,fun b => (hp b).flip⟩
  | @both X Y f g hf hg ih ij =>
    change X.I ⊕ Y.I at i
    cases i with
    | inl i =>
      obtain ⟨B,p,hp⟩ := ih i
      exact ⟨_,p.left Y,fun b => (hp b).both hg⟩
    | inr j =>
      obtain ⟨B,p,hp⟩ := ij j
      exact ⟨_,p.right X,fun b => hf.both (hp b)⟩

end Cut
end
end ReadOnce
