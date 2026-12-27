import Tower.PairingSource
import Tower.PairingCharacters

namespace Seven.Tower.Pairing
open RationalSites Primes.Data NeighborPicard
noncomputable section

namespace PairSeed

def sourcePoint (s : PairSeed) (right : Bool) : (geometric s.twist).M :=
  s.sourceClass right (root (s.radicand right)) (sq _)

theorem sourcePoint_action (s : PairSeed) (right : Bool) (g : Absolute) :
    (geometric s.twist).act g (s.sourcePoint right) =
      if character (s.radicand right) g then -s.sourcePoint right else s.sourcePoint right := by
  change send s.twist g.toAlgHom (s.sourceClass right _ _) = _
  rw [send_sourceClass]
  have h := quadratic_root_sign (s.radicand right) g
  cases e : character (s.radicand right) g
  · simp only [e, Bool.false_eq_true, ite_false] at h ⊢
    unfold sourcePoint
    congr 1
  · simp only [e, ite_true] at h ⊢
    have he : (root (s.radicand right))^2 = algebraMap ℚ L (s.radicand right) := sq _
    change s.sourceClass right (g (root (s.radicand right))) _ = -(s.sourceClass right _ he)
    refine Eq.trans ?_ (s.source_class_neg right (root (s.radicand right)) he)
    congr 1

theorem sourcePoint_local (s : PairSeed) (right : Bool) (v : Place) :
    (geometric s.twist).embed v (s.sourcePoint right) =
      s.sourceClass right (Jacobian.incl v (root (s.radicand right)))
        (by rw [← map_pow,sq,AlgHom.commutes]) :=
  s.send_sourceClass right (Jacobian.incl v) _ _

/-- The signed divisor cocycle in the actual geometric coefficient group. -/
def representative (s : PairSeed) (right : Bool)
    (localTrivial : ∀ v, ∃ E : (geometric s.twist).L v, ∀ g,
      (geometric s.twist).embed v
        (signCochain (geometric s.twist) (s.sourcePoint right) (character (s.radicand right))
          (rational.res v g)) = (geometric s.twist).localAct v g E - E) :
      (geometric s.twist).cycles :=
  signCycle _ (s.sourcePoint right) (character (s.radicand right))
    (quadratic_character_lc _) (character_mul _) (s.sourcePoint_action right) localTrivial

def correctionScale : PairSeed → ℚ
  | .positive85121 => 3/(32*85121)
  | .positive3617 => 3/(32*3617)
  | _ => 0

def correctionConstant : PairSeed → ℚ
  | .minus79 => 32/3
  | .common85121 => 1
  | _ => 255/32

def correction (s : PairSeed) : L :=
  algebraMap ℚ L s.correctionConstant +
    algebraMap ℚ L s.correctionScale * (root s.a * root s.b)

def correctionConjugate (s : PairSeed) : L :=
  algebraMap ℚ L s.correctionConstant -
    algebraMap ℚ L s.correctionScale * (root s.a * root s.b)

private theorem correction_norm (s : PairSeed) :
    s.correction * s.correctionConjugate =
      algebraMap ℚ L (s.correctionConstant^2 - s.correctionScale^2 * (s.a*s.b)) := by
  unfold correction correctionConjugate
  rw [show ∀ x y : L, (x+y)*(x-y) = x^2-y^2 by intro x y; ring]
  simp only [mul_pow,sq,map_sub,map_mul,map_pow]

theorem correction_nonzero (s : PairSeed) : s.correction ≠ 0 ∧ s.correctionConjugate ≠ 0 := by
  have h := s.correction_norm
  have hn : s.correctionConstant^2 - s.correctionScale^2 * (s.a*s.b) ≠ 0 := by
    cases s <;> norm_num [correctionConstant,correctionScale,a,b]
  exact mul_ne_zero_iff.mp (h.symm ▸ (map_ne_zero (algebraMap ℚ L)).mpr hn)

theorem correction_action (s : PairSeed) (g : Absolute) :
    g s.correction = (if swaps (s.bits g) then s.correctionConjugate else s.correction) ∧
    g s.correctionConjugate = (if swaps (s.bits g) then s.correction else s.correctionConjugate) := by
  simp only [correction,correctionConjugate,map_add,map_sub,map_mul,AlgEquiv.commutes,s.product_root_sign g]
  cases swaps (s.bits g) <;> simp [sub_eq_add_neg]

/-- The correction is fixed globally, including its choice at the common-character seed. -/
def globalCorrection (s : PairSeed) (g h : Absolute) : L :=
  cochain s.correction s.correctionConjugate (s.bits g) (s.bits h)

theorem globalCorrection_lc (s : PairSeed) : IsLocallyConstant (Function.uncurry s.globalCorrection) :=
  ((s.bits_lc.comp_continuous continuous_fst).prodMk
    (s.bits_lc.comp_continuous continuous_snd)).comp
    (fun x => cochain s.correction s.correctionConjugate x.1 x.2)

theorem globalCorrection_boundary (s : PairSeed) (g h k : Absolute) :
    g (s.globalCorrection h k) / s.globalCorrection (g*h) k *
      s.globalCorrection g (h*k) / s.globalCorrection g h =
        (algebraMap ℚ L (crossEval s.left s.right)) ^
          exp (s.bits g) (s.bits h) (s.bits k) := by
  unfold globalCorrection
  rw [s.bits_mul g h,s.bits_mul h k]
  refine (global_coboundary_at g.toRingEquiv (s.correction_nonzero).1 (s.correction_nonzero).2
    (s.bits g) (s.bits h) (s.bits k) (s.correction_action g).1 (s.correction_action g).2).trans ?_
  rw [s.correction_norm,s.reciprocity_value]
  cases s
  · congr 2
    norm_num [correctionConstant,correctionScale,a,b]
  · simp [bits,a,b,common_exponent]
  · congr 2
    norm_num [correctionConstant,correctionScale,a,b]
  · congr 2
    norm_num [correctionConstant,correctionScale,a,b]

#print axioms sourcePoint_action
#print axioms sourcePoint_local
#print axioms globalCorrection_boundary
end PairSeed
end
end Seven.Tower.Pairing
