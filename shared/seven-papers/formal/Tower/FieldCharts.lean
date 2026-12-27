import Tower.FieldTheorem
import Tower.SignedAlbanese
import Tower.UniformStandardTwists

namespace Seven.Tower.Curves
open Primes Primes.Data Jacobian Compare RationalSites Seven.Tower.Norm
open Seven.Tower.Ambient Seven.Tower.Isogeny Seven.Tower.Pairing Seven.Tower.Uniform
noncomputable section
attribute [local instance] Primes.Data.normNumberField

theorem half_left_model (V : Concrete) (x : Pic L) : ∃ y, y+y = x := by
  obtain ⟨y,hy⟩ := V.half_left 1 x
  refine ⟨y,?_⟩
  change (2:ℕ) • y = x at hy
  rw [two_smul] at hy
  exact hy

structure FieldGeometry (D : Data) where
  disc : ∀ x : Pic L, IsLocallyConstant fun g : Absolute => Jacobian.geometric.act g x
  branch : ∀ (n : ℕ) (d : ℚ), d ≠ 0 →
    PointModel D n (modelPoint originalEmbedding) (algebraMap ℚ (D.K n) d) (J D n d)
  cassels : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) → CasselsLaw D n d
  product : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) →
    Seven.Tower.CT.QuadraticLaw (actual D n d) (D.stepSign n)

def FieldGeometry.toGeometry {D : Data} (f : FieldGeometry D) (V : Concrete) :
    Geometry D :=
  NormReview.geometry D (half_left_model V) f.disc f.branch f.cassels f.product

variable {V : Concrete} {Kum : KummerTheorem} (C : Charts V Kum)

/-- The same geometric isogeny and Kummer identifications for all
integer twists used by both the fixed archive and arbitrary prime sets. -/
def Charts.standard
    (j : ∀ t : ℚ, t ≠ 0 → Diagonal.Reduced (left t).Classes)
    (b : ∀ t : ℚ, t ≠ 0 → Diagonal.Reduced (right t).Classes) : RationalTwistCharts where
  richelot := V
  kummer := Kum
  jChecks d hd := C.j d hd d rfl
  bChecks d hd := C.b d hd d rfl
  mwJ := C.fgJ
  mwB := C.fgB
  reducedJ := j
  reducedB := b

variable (I : Signed.Involutions)
def AuxEvaluation : Prop :=
  ∀ (d : ℚ) [NeZero d], Signed.Evaluation I
    (V.rightChart Kum d (NeZero.ne d)).squareclasses

structure AtDivisors (s : PairSeed)
    (hx : (Signed.eigen s false).Soluble) (hy : (Signed.eigen s true).Soluble) where
  G : SignedAPFormula s I hx hy (C.p _ s.twist_ne).b
  ap : DivisorRule G
  exceptional : ExceptionalRows G
  outside : GoodRows G

def AP : Prop :=
  ∀ s : PairSeed, s.GlobalUse → ∀ hx hy, Nonempty (AtDivisors C I s hx hy)

theorem onSigns (p : AP C I) (s : PairSeed) :
    Signed.OnSigns I s (C.p _ s.twist_ne).b := by
  intro hx hy
  obtain ⟨H⟩ := p s s.global_use hx hy
  exact signed_evaluation _ H.ap H.exceptional H.outside

theorem four (eval : AuxEvaluation (V:=V) (Kum:=Kum) I) (p : AP C I) :
    ∀ s, C.MarkedPair s :=
  fun s => C.computed I s (eval s.twist) (onSigns C I p s)

variable {B : FixedField.Built} (F : FullPrimeFamily B)

def start (eval : AuxEvaluation (V:=V) (Kum:=Kum) I) (p : AP C I)
    {T : SeedModel (data F) false false} (R : System F T) : Ground F where
  models u v := (C.atSeed (data F) u v).seed
  dual u v _ := C.polar (data F) u v
  evaluation u v h := Signed.from_signs I _ _ _
    (C.rules I (fun s => eval s.twist) (onSigns C I p) (data F) u v h)
  packet := R.packet

end
#print axioms FieldGeometry.toGeometry
#print axioms four
#print axioms start
end Seven.Tower.Curves
