import Tower.IsogenyGeometry
import Tower.KummerDual

namespace Seven.Tower.Isogeny
open NumberField Seven.Descent Seven.Descent.Global Seven.Tower.Dual Seven.Tower.Norm
  Seven.Tower.RationalSites Seven.Tower.Primes.Data
open Seven.Tower.Ambient (H raw doubling mapH mapLift extend)
noncomputable section

structure Roots {A : Type} [Field A] [Algebra ℚ A]
    (e : PairIndex ≃ (A →ₐ[ℚ] L)) (u : A) where
  val : PairIndex → L
  sq : ∀ i, val i ^ 2 = e i u

def chooseRoots {A : Type} [Field A] [Algebra ℚ A]
    (e : PairIndex ≃ (A →ₐ[ℚ] L)) (u : A) : Roots e u where
  val i := (IsAlgClosed.exists_pow_nat_eq (e i u) (by decide : 0 < 2)).choose
  sq i := (IsAlgClosed.exists_pow_nat_eq (e i u) (by decide : 0 < 2)).choose_spec

open Classical in
def signBit (x y : L) : Bit := if x = y then 0 else 1

theorem signBit_mul {x y z w : L} (hxy : x^2 = y^2) (hzw : z^2 = w^2)
    (hy : y ≠ 0) (hw : w ≠ 0) :
    signBit (x*z) (y*w) = signBit x y + signBit z w := by
  classical
  have hn : -(y*w) ≠ y*w := neg_ne_self.mpr (mul_ne_zero hy hw)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzw with rfl | rfl <;>
    simp [signBit,neg_ne_self.mpr hy,neg_ne_self.mpr hw,hn]

def Roots.signs {A : Type} [Field A] [Algebra ℚ A]
    {e : PairIndex ≃ (A →ₐ[ℚ] L)} {u : A} (U : Roots e u) (g : Absolute) : Signs :=
  fromSigns (fun i => signBit (g (U.val (preimageIndex e g i))) (U.val i))

theorem Roots.sign_sq {A : Type} [Field A] [Algebra ℚ A]
    {e : PairIndex ≃ (A →ₐ[ℚ] L)} {u : A} (U : Roots e u) (g : Absolute) (i : PairIndex) :
    (g (U.val (preimageIndex e g i)))^2 = (U.val i)^2 := by
  rw [← map_pow,U.sq,U.sq,preimageIndex_apply,g.apply_symm_apply]

theorem Roots.ne_zero {A : Type} [Field A] [Algebra ℚ A]
    {e : PairIndex ≃ (A →ₐ[ℚ] L)} {u : A} (U : Roots e u) (hu : u ≠ 0) (i : PairIndex) :
    U.val i ≠ 0 := by
  intro h
  exact (map_ne_zero (e i)).mpr hu ((U.sq i).symm.trans (by rw [h,zero_pow (by decide)]))

def Roots.norm {a : Side} {u : K a} (U : Roots (labels a) u) (b : Side) (c : Bool) :
    Roots (labels b) (normInto a b c u) where
  val i := U.val (i.1 ^^ c,false) * U.val (i.1 ^^ c,true)
  sq i := by
    rw [mul_pow,U.sq,U.sq]
    exact (embedding_transfer a b c i.1 i.2 u).symm

private theorem roots_sum (s : Signs) (p c q : Bool) :
    readSign (diag (switch c (sums s))) (p,q) =
      readSign s (p ^^ c,false) + readSign s (p ^^ c,true) := by
  cases p <;> cases c <;> cases q <;> rfl

theorem Roots.norm_signs {a b : Side} {u : K a} (U : Roots (labels a) u) (hu : u ≠ 0)
    (c : Bool) (g : Absolute) :
    (U.norm b c).signs g = diag (switch c (sums (U.signs g))) := by
  have h (p q : Bool) : readSign ((U.norm b c).signs g) (p,q) =
      readSign (diag (switch c (sums (U.signs g)))) (p,q) := by
    rw [roots_sum]
    simp only [Roots.signs,read_from]
    change signBit (g (U.val ((preimageIndex (labels b) g (p,q)).1 ^^ c,false) *
        U.val ((preimageIndex (labels b) g (p,q)).1 ^^ c,true))) _ = _
    rw [index_block,map_mul]
    have comm : ((p ^^ swapsPairs g) ^^ c) = ((p ^^ c) ^^ swapsPairs g) := by
      cases p <;> cases c <;> cases swapsPairs g <;> rfl
    rw [comm]
    let i := preimageIndex (labels a) g (p ^^ c,false)
    let j := preimageIndex (labels a) g (p ^^ c,true)
    have e := signBit_mul (U.sign_sq g (p ^^ c,false)) (U.sign_sq g (p ^^ c,true))
      (U.ne_zero hu _) (U.ne_zero hu _)
    have hrow := index_row a g (p ^^ c)
    change signBit (g (U.val ((p ^^ c) ^^ swapsPairs g,false)) *
      g (U.val ((p ^^ c) ^^ swapsPairs g,true)))
      (U.val (p ^^ c,false) * U.val (p ^^ c,true)) =
      signBit (g (U.val i)) (U.val (p ^^ c,false)) +
        signBit (g (U.val j)) (U.val (p ^^ c,true))
    rcases hrow with hrow | hrow
    · have ⟨hi,hj⟩ := Prod.mk.inj hrow
      rw [hi,hj] at e
      rw [show i = _ from hi,show j = _ from hj]
      exact e
    · have ⟨hi,hj⟩ := Prod.mk.inj hrow
      rw [hi,hj] at e
      rw [show i = _ from hi,show j = _ from hj]
      exact (congrArg (fun z => signBit z _) (mul_comm _ _)).trans e
  exact Prod.ext (Prod.ext (h false false) (h false true)) (Prod.ext (h true false) (h true true))

variable {C D : Coeff rational}

def cocycleClass (C : Coeff rational) (z : (raw C).cycles)
    (hz : ∀ g, (2:ℕ) • z.val g = 0) : H C :=
  (doubling C).proj ⟨(z,0),by
    change (2:ℕ) • z.val - (raw C).boundary 0 = 0
    rw [map_zero,sub_zero]
    exact funext hz⟩

theorem map_cocycleClass (f : C.Hom D) (z : (raw C).cycles)
    (hz : ∀ g, (2:ℕ) • z.val g = 0) :
    mapH f (cocycleClass C z hz) =
      cocycleClass D ((extend f).onCycles z) (fun g => by
        change (2:ℕ) • f.f (z.val g) = 0
        rw [← map_nsmul,hz,map_zero]) := by
  apply congrArg (doubling D).proj
  exact Subtype.ext (Prod.ext rfl f.f.map_zero)

/-- Shapiro and Kummer expressed on representatives in the project's
actual doubling cone. The chosen roots give the simultaneous cocycle. -/
structure KummerChart (C : Coeff rational) {A : Type} [Field A] [Algebra ℚ A]
    {e : PairIndex ≃ (A →ₐ[ℚ] L)} (W : WeilChart C e) where
  squareclasses : H C ≃+ Additive (Sq A)
  read : ∀ (u : A), u ≠ 0 → ∀ (U : Roots e u) (x : H C),
    squareclasses x = Additive.ofMul (cl u) ↔
      ∃ (z : (raw C).cycles) (hz : ∀ g, (2:ℕ) • z.val g = 0),
        x = cocycleClass C z hz ∧ ∀ g, W.bits ⟨z.val g,hz g⟩ = U.signs g

theorem KummerChart.unique {A : Type} [Field A] [Algebra ℚ A]
    {e : PairIndex ≃ (A →ₐ[ℚ] L)} {W : WeilChart C e} (T U : KummerChart C W) :
    T.squareclasses = U.squareclasses := by
  ext x
  obtain ⟨u,hu⟩ := quotient_sq_surjective A (T.squareclasses x).toMul
  have h : T.squareclasses x = Additive.ofMul (cl (u : A)) :=
    (congrArg Additive.ofMul hu.symm).trans (congrArg Additive.ofMul (cl_unit u).symm)
  have R := chooseRoots e (u : A)
  exact h.trans ((U.read _ u.ne_zero R x).mpr ((T.read _ u.ne_zero R x).mp h)).symm

/-- General cohomological realization with surjective geometric doubling. -/
def KummerTheorem : Prop :=
  ∀ (P : OddModel) {A : Type} [Field A] [NumberField A] [Algebra ℚ A]
    (R : QuarticRoots P A) (d : ℚ) (_hd : d ≠ 0) (W : WeilChart (twisted P.geometric d) R.label),
    Function.Surjective (Seven.Tower.Ambient.twice (twisted P.geometric d).M) →
      Nonempty (KummerChart (twisted P.geometric d) W)

theorem norm_naturality {a b : Side}
    {W : WeilChart C (labels a)} {V : WeilChart D (labels b)}
    (T : KummerChart C W) (U : KummerChart D V)
    (f : C.Hom D) (c : Bool)
    (geom : ∀ z, V.bits (onTwo f z) = diag (switch c (sums (W.bits z))))
    (u : K a) (x : H C) (hx : T.squareclasses x = Additive.ofMul (cl u)) :
    U.squareclasses (mapH f x) = Additive.ofMul (cl (normInto a b c u)) := by
  by_cases hu : u = 0
  · subst u
    have hx0 : x = 0 := T.squareclasses.injective (by simpa [cl] using hx)
    rw [hx0,map_zero,map_zero,normInto_zero]
    simp [cl]
  let R := chooseRoots (labels a) u
  obtain ⟨z,hz,rfl,hs⟩ := (T.read _ hu R _).mp hx
  have hN : normInto a b c u ≠ 0 := (Units.map (normInto a b c) (Units.mk0 u hu)).ne_zero
  refine (U.read _ hN (R.norm b c) _).mpr ⟨(extend f).onCycles z,fun g => ?_,?_⟩
  · change (2:ℕ) • f.f (z.val g) = 0
    rw [← map_nsmul,hz,map_zero]
  · refine ⟨map_cocycleClass f z hz,fun g => ?_⟩
    change V.bits (onTwo f ⟨z.val g,hz g⟩) = _
    rw [geom,hs,Roots.norm_signs R hu]

end
end Seven.Tower.Isogeny
