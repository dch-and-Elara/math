import Tower.IsogenyPic
import Tower.IsogenyGalois

namespace Seven.Tower.Isogeny
open Seven.Descent Seven.Descent.Global Seven.Tower.Dual Seven.Tower.Norm
  Seven.Tower.RationalSites Seven.Tower.Primes.Data Polynomial
noncomputable section

def bracketPoly (p q : L[X]) : L[X] := p.derivative*q-p*q.derivative

def splitDet (f : Fin 3 → L[X]) : L :=
  Matrix.det (fun i j : Fin 3 => (f i).coeff j.val)

/-- Coordinate changes on the function fields of the hyperelliptic models. -/
structure Frame where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  y : ℚ
  mobius : a*d-b*c ≠ 0
  y_ne : y ≠ 0

def Frame.den (F : Frame) (x : L) : L := (F.c:L)*x+(F.d:L)
def Frame.x (F : Frame) (x : L) : L := ((F.a:L)*x+(F.b:L))/F.den x

def Frame.multiplier (F : Frame) (x : L) : L := (F.y:L)/F.den x ^ 3

structure QuarticRoots (P : OddModel) (A : Type) [Field A] [Algebra ℚ A] where
  label : PairIndex ≃ (A →ₐ[ℚ] L)
  theta : A
  distinct : Function.Injective (fun i => label i theta)
  nonzero : ∀ i, label i theta ≠ 0
  root : ∀ i, (P.polynomial L).eval (label i theta) = 0
  rational : (P.polynomial L).eval 0 = 0

def cyclicBrackets (f : Fin 3 → L[X]) : Fin 3 → L[X] :=
  ![bracketPoly (f 1) (f 2),bracketPoly (f 0) (f 1),bracketPoly (f 2) (f 0)]

def block (p : Bool) : Fin 3 := if p then 2 else 1

open Classical in
/-- Equation-level hypotheses of the nonsingular Richelot theorem with
one rational pair and a quadratic field of pairs. -/
structure Certificate (P Q : OddModel) {A B : Type} [Field A] [Field B] [Algebra ℚ A]
    [Algebra ℚ B] (R : QuarticRoots P A) (T : QuarticRoots Q B) where
  disc : ℚ
  disc_ns : ¬IsSquare disc
  radical : L
  radical_sq : radical^2 = (disc:L)
  factors : Fin 3 → L[X]
  leading : ∃ m : ℚ, m ≠ 0 ∧ ∀ i, (factors i).natDegree = 2 ∧ (factors i).coeff 2 = (m:L)
  determinant : splitDet factors ≠ 0
  stable₀ : ∀ g : Absolute, (factors 0).map g.toRingEquiv.toRingHom = factors 0
  stablePair : ∀ (g : Absolute) p, (factors (block p)).map g.toRingEquiv.toRingHom =
    factors (block (p ^^ decide (g radical ≠ radical)))
  sourceFrame : Frame
  targetFrame : Frame
  source_eq : ∀ x, sourceFrame.den x ≠ 0 →
    (sourceFrame.multiplier x)^2 * (P.polynomial L).eval x =
      ∏ i : Fin 3, (factors i).eval (sourceFrame.x x)
  target_eq : ∀ x, targetFrame.den x ≠ 0 →
    (targetFrame.multiplier x)^2 * (Q.polynomial L).eval x =
      (∏ i : Fin 3, (cyclicBrackets factors i).eval (targetFrame.x x)) /
        ((disc:L) * splitDet factors ^ 3)
  sourceBranches : ∀ i,
    sourceFrame.den (R.label i R.theta) ≠ 0 ∧
    (factors (block i.1)).eval (sourceFrame.x (R.label i R.theta)) = 0
  targetBranches : ∀ i,
    targetFrame.den (T.label i T.theta) ≠ 0 ∧
    (cyclicBrackets factors (block i.1)).eval (targetFrame.x (T.label i T.theta)) = 0

abbrev GeomTwo (C : Coeff rational) := (Seven.Tower.Ambient.twice C.M).ker

def onTwo {C D : Coeff rational} (f : C.Hom D) : GeomTwo C →+ GeomTwo D where
  toFun x := ⟨f.f x.val,by
    change (2:ℕ) • f.f x.val = 0
    rw [← map_nsmul,show (2:ℕ) • x.val = 0 from x.property,map_zero]⟩
  map_add' x y := Subtype.ext (map_add f.f x.val y.val)
  map_zero' := Subtype.ext (map_zero f.f)

def actTwo (C : Coeff rational) (g : Absolute) : GeomTwo C →+ GeomTwo C where
  toFun x := ⟨C.act g x.val,by
    change (2:ℕ) • C.act g x.val = 0
    rw [← map_nsmul,show (2:ℕ) • x.val = 0 from x.property,map_zero]⟩
  map_add' x y := Subtype.ext (map_add (C.act g) x.val y.val)
  map_zero' := Subtype.ext (map_zero (C.act g))

structure WeilChart (C : Coeff rational) {A : Type} [Field A] [Algebra ℚ A]
    (e : PairIndex ≃ (A →ₐ[ℚ] L)) where
  bits : GeomTwo C ≃+ Signs
  equivariant : ∀ g x, bits (actTwo C g x) = permute e g (bits x)

def WeilChart.twist {C : Coeff rational} {A : Type} [Field A] [Algebra ℚ A]
    {e : PairIndex ≃ (A →ₐ[ℚ] L)} (W : WeilChart C e) (d : ℚ) :
    WeilChart (twisted C d) e where
  bits := W.bits
  equivariant g x := by
    change GeomTwo C at x
    have he : actTwo (twisted C d) g x = actTwo C g x := by
      apply Subtype.ext
      change (if character d g then -(C.act g) else C.act g) x.val = C.act g x.val
      split
      · change -(C.act g x.val) = C.act g x.val
        have h := (actTwo C g x).property
        change (2:ℕ) • C.act g x.val = 0 at h
        exact neg_eq_iff_add_eq_zero.mpr (by simpa only [two_nsmul] using h)
      · rfl
    change W.bits (actTwo (twisted C d) g x) = _
    rw [he]
    exact W.equivariant g x

/-- Point functor and Weil-sign conclusions of the polarized Richelot theorem.
The kernel spans the two quartic branch pairs, whose signs are 1100 and 0011. -/
structure Realization (P Q : OddModel) {A B : Type} [Field A] [Field B] [Algebra ℚ A]
    [Algebra ℚ B] (R : QuarticRoots P A) (T : QuarticRoots Q B) where
  dual : Seven.Tower.Ambient.Duality P.geometric Q.geometric
  onto_f : Function.Surjective dual.f.f
  onto_g : Function.Surjective dual.g.f
  left : WeilChart P.geometric R.label
  right : WeilChart Q.geometric T.label
  ker_f : ∀ x : GeomTwo P.geometric, dual.f.f x.val = 0 ↔ sums (left.bits x) = 0
  ker_g : ∀ x : GeomTwo Q.geometric, dual.g.f x.val = 0 ↔ sums (right.bits x) = 0

def RichelotTheorem : Prop :=
  ∀ (P Q : OddModel) {A B : Type} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
    (R : QuarticRoots P A) (T : QuarticRoots Q B),
    Certificate P Q R T → Nonempty (Realization P Q R T)

namespace Realization
variable {P Q : OddModel} {A B : Type} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
  {R : QuarticRoots P A} {T : QuarticRoots Q B} (V : Realization P Q R T)

include V in
theorem half_left (d : ℚ) :
    Function.Surjective (Seven.Tower.Ambient.twice (twisted P.geometric d).M) := by
  intro x
  obtain ⟨y,hy⟩ := V.onto_g x
  obtain ⟨z,hz⟩ := V.onto_f y
  exact ⟨z,(V.dual.gf z).symm.trans (congrArg V.dual.g.f hz |>.trans hy)⟩

include V in
theorem half_right (d : ℚ) :
    Function.Surjective (Seven.Tower.Ambient.twice (twisted Q.geometric d).M) := by
  intro x
  obtain ⟨y,hy⟩ := V.onto_f x
  obtain ⟨z,hz⟩ := V.onto_g y
  exact ⟨z,(V.dual.fg z).symm.trans (congrArg V.dual.f.f hz |>.trans hy)⟩

def geom : Signs →+ Signs :=
  V.left.bits.toAddMonoidHom.comp ((onTwo V.dual.g).comp V.right.bits.symm.toAddMonoidHom)

theorem geom_ker (s : Signs) : V.geom s = 0 ↔ sums s = 0 := by
  change V.left.bits (onTwo V.dual.g (V.right.bits.symm s)) = 0 ↔ _
  rw [AddEquiv.map_eq_zero_iff]
  change onTwo V.dual.g (V.right.bits.symm s) = 0 ↔ _
  rw [← Subtype.val_inj]
  change V.dual.g.f (V.right.bits.symm s).val = 0 ↔ _
  rw [V.ker_g,V.right.bits.apply_symm_apply]

theorem geom_im (s : Signs) : sums (V.geom s) = 0 := by
  let x := V.right.bits.symm s
  apply (V.ker_f (onTwo V.dual.g x)).mp
  change V.dual.f.f (V.dual.g.f x.val) = 0
  rw [V.dual.fg]
  exact x.property

theorem geom_equivariant (g : Absolute) (s : Signs) :
    V.geom (permute T.label g s) = permute R.label g (V.geom s) := by
  have h := V.right.equivariant g (V.right.bits.symm s)
  rw [V.right.bits.apply_symm_apply] at h
  change V.left.bits (onTwo V.dual.g (V.right.bits.symm (permute T.label g s))) =
    permute R.label g (V.left.bits (onTwo V.dual.g (V.right.bits.symm s)))
  rw [← h,V.right.bits.symm_apply_apply,← V.left.equivariant]
  apply congrArg V.left.bits
  apply Subtype.ext
  exact V.dual.g.eqv g (V.right.bits.symm s).val

end Realization
end
end Seven.Tower.Isogeny
