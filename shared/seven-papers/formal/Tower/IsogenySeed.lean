import Tower.IsogenyCertificate
import Tower.IsogenyKummer
import Tower.IsogenyPointBits
import Tower.SeedModel

namespace Seven.Tower.Isogeny
open Seven.Tower.Ambient (Input Duality mapH Compatible Etale Points BranchBits
  H Coordinate Evaluation localH place connect LocalPts loc forgetTwo localDim)
open Seven.Descent Seven.Descent.Global Seven.Tower.RationalSites
open Seven.Tower.Curves Seven.Tower.Dual Seven.Tower.Norm
noncomputable section
set_option maxHeartbeats 700000

abbrev Concrete := Realization source target (rootData .J) (rootData .B)
private abbrev LeftCoeff := Seven.Tower.Ambient.left
private abbrev RightCoeff := Seven.Tower.Ambient.right

/-- The existing local checks with the global étale coordinate fixed by
the Kummer construction. -/
structure EtaleChecks {C : Coeff rational} (h : Compatible C) (a : Side) (d : ℤ)
    (e : H C ≃+ Additive (Sq (K a))) where
  ev : ∀ v, Coordinate C a v
  natural : ∀ v x, ev v (localH (place v.val) h x) =
    Additive.ofMul (localize a v.val.val (e x).toMul)
  branch : ∃ w, e (connect C w) = Additive.ofMul (cl (-(d : K a)*theta a))
  affine : ∀ v, Evaluation (ev v) d
  size : ∀ v : RecordedPlace, (Seven.Tower.Ambient.twice (LocalPts C (place v.val))).range.index =
    2^localDim a v.val.val
  good : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    ((monicQuintic a d).map (Int.castRingHom (ZMod p))).Separable →
    ∀ x, loc h ⟨p,.inr hp⟩ (forgetTwo C x) = 0 ↔ Unramified p (e x).toMul

def EtaleChecks.toEtale {C : Coeff rational} {h : Compatible C} {a : Side} {d : ℤ}
    {e : H C ≃+ Additive (Sq (K a))} (T : EtaleChecks h a d e) : Etale h a d :=
  ⟨e,T.ev,T.natural,T.branch,T.affine,T.size,T.good⟩

structure SeedWithMaps (D : Primes.Data) (u v : Bool) where
  seed : SeedModel D u v
  phi : Input.BranchMap seed.I
  left_chart : phi.j = seed.j.e
  right_chart : phi.b = seed.b.e

def SeedWithMaps.polarized {D : Primes.Data} {u v : Bool} (S : SeedWithMaps D u v)
    (q : CT.Form (Old.fromJ D u v)) (p : CT.Form (Old.fromB D u v))
    (adj : ∀ y x, p.b y (S.seed.I.dual.f.push x) = q.b (S.seed.I.dual.g.push y) x) :
    S.seed.Polarized :=
  ⟨S.phi,S.left_chart,S.right_chart,q,p,adj⟩

namespace Realization

/-- Rational two-torsion of the original twisted Jacobian in branch coordinates. -/
def Jbits (V : Concrete) (d : ℚ) (hd : d ≠ 0) : BranchBits .J d (Points (LeftCoeff d)) :=
  (V.left.twist d).branchBits .J d hd

/-- Rational two-torsion of the twisted Richelot neighbour in branch coordinates. -/
def Bbits (V : Concrete) (d : ℚ) (hd : d ≠ 0) : BranchBits .B d (Points (RightCoeff d)) :=
  (V.right.twist d).branchBits .B d hd

def duality (V : Concrete) (d : ℚ) : Duality (LeftCoeff d) (RightCoeff d) :=
  Ambient.twistDuality V.dual d

def leftChart (V : Concrete) (H : KummerTheorem) (d : ℚ) (hd : d ≠ 0) :
    KummerChart (LeftCoeff d) (V.left.twist d) :=
  Classical.choice (H source (rootData .J) d hd (V.left.twist d) (V.half_left d))

def rightChart (V : Concrete) (H : KummerTheorem) (d : ℚ) (hd : d ≠ 0) :
    KummerChart (RightCoeff d) (V.right.twist d) :=
  Classical.choice (H target (rootData .B) d hd (V.right.twist d) (V.half_right d))

theorem concrete_gal (V : Concrete) :
    V.geom i2 = (V.geom i1).swap :=
  geometric_gal V.geom V.geom_ker V.geom_im V.geom_equivariant

theorem geom_image (V : Concrete) (s : Signs) :
    (∃ t, V.geom t = s) ↔ sums s = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact V.geom_im t
  · intro h
    obtain ⟨p,rfl⟩ := (dup_iff s).mp h
    obtain ⟨c,hc⟩ := richelot V.geom V.geom_ker V.geom_im V.concrete_gal
    refine ⟨lift (switch c p),?_⟩
    rw [hc]
    cases c <;> simp [sums,lift,switch]

theorem cohomological_norm (V : Concrete) (Kum : KummerTheorem) {d : ℚ} (hd : d ≠ 0)
    (c : Bool) (hc : ∀ s, V.geom s = diag (switch c (sums s)))
    (u : F) (x : H (RightCoeff d))
    (hx : (V.rightChart Kum d hd).squareclasses x =
      Additive.ofMul (Seven.Descent.Global.cl u)) :
    (V.leftChart Kum d hd).squareclasses (mapH (V.duality d).g x) =
      Additive.ofMul (Seven.Descent.Global.cl (image c u)) := by
  have hm (z : GeomTwo (RightCoeff d)) :
      (V.left.twist d).bits (onTwo (V.duality d).g z) =
        diag (switch c (sums ((V.right.twist d).bits z))) := by
    change GeomTwo target.geometric at z
    have h := hc (V.right.bits z)
    change V.left.bits (onTwo V.dual.g (V.right.bits.symm (V.right.bits z))) = _ at h
    exact (congrArg (fun t => V.left.bits (onTwo V.dual.g t))
      (V.right.bits.symm_apply_apply z)).symm.trans h
  exact (norm_naturality (V.rightChart Kum d hd) (V.leftChart Kum d hd) (V.duality d).g
    c hm u x hx).trans (congrArg (fun t => Additive.ofMul (Seven.Descent.Global.cl t))
      (normInto_image c u))

theorem dual_norm (V : Concrete) (Kum : KummerTheorem) {d : ℚ} (hd : d ≠ 0) :
    ∃ c, ∀ x : H (RightCoeff d), (V.leftChart Kum d hd).squareclasses (mapH (V.duality d).g x) =
      transfer .B .J c ((V.rightChart Kum d hd).squareclasses x) := by
  obtain ⟨c,hc⟩ := richelot V.geom V.geom_ker V.geom_im V.concrete_gal
  refine ⟨c,fun x => ?_⟩
  obtain ⟨u,hu⟩ := quotient_sq_surjective F ((V.rightChart Kum d hd).squareclasses x).toMul
  have h : (V.rightChart Kum d hd).squareclasses x = Additive.ofMul (cl (u : F)) :=
    (congrArg Additive.ofMul hu.symm).trans (congrArg Additive.ofMul (cl_unit u).symm)
  rw [V.cohomological_norm Kum hd c hc _ _ h,h,transfer_dual]

/-- Install the Richelot maps while using the seed's existing point and
local descent data. -/
def seedWithIsogeny (V : Concrete) {D : Primes.Data} {u v : Bool} (S : SeedModel D u v) :
    SeedModel D u v :=
  { S with I := { S.I with dual := V.duality (scalar D u v) } }

def branchMap (V : Concrete) (H : KummerTheorem) {d : ℚ} (I : Input d)
    (h : I.dual = V.duality d) : Input.BranchMap I where
  j := (V.leftChart H d I.nonzero).squareclasses
  b := (V.rightChart H d I.nonzero).squareclasses
  geom := V.geom
  ker := V.geom_ker
  im := V.geom_im
  gal := concrete_gal V
  norm c hc t x hx := by
    rw [h]
    exact cohomological_norm V H I.nonzero c hc t x hx

def seedBranchMap (V : Concrete) (H : KummerTheorem) {D : Primes.Data} {u v : Bool}
    (S : SeedModel D u v) : Input.BranchMap (V.seedWithIsogeny S).I :=
  V.branchMap H (V.seedWithIsogeny S).I rfl

/-- Build a seed with the very same global coordinates used in the norm
calculation. The two comparisons with its étale diagrams are definitional. -/
def seedFromChecks (V : Concrete) (Kum : KummerTheorem)
    (D : Primes.Data) (u v : Bool) (hd : scalar D u v ≠ 0)
    (fgJ : Module.Finite ℤ (Points (LeftCoeff (scalar D u v))))
    (fgB : Module.Finite ℤ (Points (RightCoeff (scalar D u v))))
    (j : EtaleChecks (Seven.Tower.Ambient.twisted_compatible (scalar D u v)) .J
      (Norm.oldJ u v).twist (V.leftChart Kum (scalar D u v) hd).squareclasses)
    (b : EtaleChecks (RicNeighbor.twisted_compatible (scalar D u v)) .B
      (Norm.oldB u v).twist (V.rightChart Kum (scalar D u v) hd).squareclasses) :
    SeedWithMaps D u v :=
  let S : SeedModel D u v :=
    ⟨{ nonzero := hd
       dual := V.duality (scalar D u v)
       fgJ := fgJ
       fgB := fgB
       jbits := V.Jbits (scalar D u v) hd
       bbits := V.Bbits (scalar D u v) hd },j.toEtale,b.toEtale⟩
  ⟨S,V.branchMap Kum S.I rfl,rfl,rfl⟩

/-- For seed étale diagrams constructed with the canonical Kummer
coordinates, these two chart equalities reduce to reflexivity. -/
def seedPolarized (V : Concrete) (H : KummerTheorem) {D : Primes.Data} {u v : Bool}
    (S : SeedModel D u v)
    (hj : (V.seedBranchMap H S).j = S.j.e)
    (hb : (V.seedBranchMap H S).b = S.b.e)
    (q : CT.Form (Old.fromJ D u v))
    (p : CT.Form (Old.fromB D u v))
    (adj : ∀ y x, p.b y ((V.duality (scalar D u v)).f.push x) =
      q.b ((V.duality (scalar D u v)).g.push y) x) :
    (V.seedWithIsogeny S).Polarized where
  phi := V.seedBranchMap H S
  left_chart := hj
  right_chart := hb
  q := q
  p := p
  adj := adj

end Realization
end

#print axioms Realization.duality
#print axioms Realization.Jbits
#print axioms Realization.Bbits
#print axioms concreteGeometry
#print axioms Realization.cohomological_norm
#print axioms Realization.dual_norm
#print axioms Realization.geom_image
#print axioms Realization.branchMap
#print axioms Realization.seedFromChecks
#print axioms Realization.seedPolarized

end Seven.Tower.Isogeny
