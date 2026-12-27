import Tower.RationalSites
import Tower.NormFixed

namespace Seven.Tower.RationalSites
open Seven.Tower.Primes.Data Seven.Tower.Norm Seven.Characters
noncomputable section
open scoped Classical

def root (d : ℚ) : L := Classical.choose
  (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ L d) (show 0 < 2 by decide))

lemma sq (d : ℚ) : root d ^ 2 = algebraMap ℚ L d :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ (show 0 < 2 by decide))

def character (d : ℚ) (σ : Absolute) := decide (σ (root d) ≠ root d)

theorem root_independent {d : ℚ} {z : L} (hz : z^2 = algebraMap ℚ L d) (σ : Absolute) :
    character d σ = decide (σ z ≠ z) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((sq d).trans hz.symm) with e|e <;>
    simp [character,e]

theorem character_one : character 1 = fun _ => false := by
  funext σ
  rw [root_independent (z:=1) (by simp)]
  simp

theorem character_mul (d : ℚ) (σ τ : Absolute) :
    character d (σ*τ) = xor (character d σ) (character d τ) := by
  have h (g : Absolute) : g (root d) = root d ∨ g (root d) = -root d := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,sq,g.commutes]
  rcases h σ with e|e <;> rcases h τ with f|f <;>
    simp [character,AlgEquiv.mul_apply,f,e]

variable (F : Primes.Data) (C : Coeff rational)

theorem char_eq (avoid : ¬ F.good 85121) {n : ℕ} (a : Cube n) :
    character (F.twist a) = fun σ => Coeff.bit a (signature F n σ) := by
  funext σ
  have sqg : (F.generator a).val ^ 2 = algebraMap ℚ L (F.twist a) := by
    simpa using congrArg Subtype.val (F.gen_sq a)
  have ne : (F.generator a).val ≠ 0 := fun e => F.gen_nonzero avoid a (Subtype.ext e)
  rw [root_independent sqg,quadratic_character]
  simp only [Coeff.bit,entry,sign]
  split
  · rename_i h
    simp [h]
  rename_i h
  have nz : -(F.generator a).val ≠ (F.generator a).val := by
    intro e
    apply ne
    linear_combination -e / 2
  simp [h,nz]

def twisted (d : ℚ) := C.twist (character d)

theorem twisted_one : twisted C 1 = C := by
  rw [twisted,character_one]
  rfl

def model : ℕ → ℚ → Coeff rational
  | 0,d => twisted C d
  | k+1,d => (twisted C d).weil (signature F (k+1))

abbrev sha (n : ℕ) (d : ℚ) := (model F C n d).Classes
abbrev points (n : ℕ) (d : ℚ) := ↥(Coeff.fixedPoints (model F C n d).act)

def classCongr {A B : Coeff rational} (e : A = B) : A.Classes ≃+ B.Classes := by
  subst B
  exact AddEquiv.refl _

def compare (avoid : ¬ F.good 85121) (m : ℕ) :
    Comparison F (sha F C) C (signature F (m+2)) where
  line a := classCongr (by
    rw [model,twisted,char_eq F avoid]
    rfl)
  top := classCongr (by rw [model,twisted_one])

end
#print axioms char_eq
#print axioms compare
end Seven.Tower.RationalSites
