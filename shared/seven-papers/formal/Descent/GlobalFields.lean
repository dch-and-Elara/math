import Descent.FirstPairModel
import Descent.Archive

namespace Seven.Descent.Global

open NumberField Polynomial Seven.Mumford
noncomputable section

abbrev S := FirstPair.S

def delta : Side → S
  | .J => ⟨2,1⟩
  | .B => FirstPair.D

instance irreducible (a : Side) : Fact (∀ r : S, r^2 ≠ delta a + 1*r) := by
  cases a
  · refine ⟨fun r h => ?_⟩
    have he : (2*r-1)^2 = 1+4*delta .J := by linear_combination 4*h
    have hn := congrArg (QuadraticAlgebra.norm (R := ℚ)) he
    rw [map_pow,show (1+4*delta .J).norm = 33 by decide +kernel] at hn
    exact (show ¬IsSquare (33 : ℚ) by decide +kernel) ⟨_,hn.symm.trans (sq _)⟩
  · exact FirstPair.extension

abbrev K (a : Side) := QuadraticAlgebra S (delta a) 1
instance quartic (a : Side) : NumberField (K a) := NumberField.of_module_finite S _
abbrev O (a : Side) := 𝓞 (K a)
def root (a : Side) : K a := ⟨0,1⟩
def rad (a : Side) : K a := ⟨⟨0,1⟩,0⟩

theorem degree (a : Side) : Module.finrank ℚ (K a) = 4 := by
  rw [← Module.finrank_mul_finrank ℚ S (K a), QuadraticAlgebra.finrank_eq_two,
    QuadraticAlgebra.finrank_eq_two]

theorem rootJ : root .J ^4 - 2*root .J ^3 - 3*root .J ^2 + 4*root .J + 1 = 0 := by
  decide +kernel

def z (a : Side) : O a := ⟨root a, by
  cases a
  · let f : ℤ[X] := X^4 + (-2*X^3 - 3*X^2 + 4*X + 1)
    refine ⟨f, monic_X_pow_add (by compute_degree!), ?_⟩
    simp [f]
    linear_combination rootJ
  · exact FirstPair.z.property⟩

def s (a : Side) : O a := ⟨rad a, by
  refine ⟨X^2-C 3, monic_X_pow_sub_C _ (by decide), ?_⟩
  simp [map_ofNat]
  cases a <;> decide +kernel⟩

theorem root_eq (a : Side) : QPoly.eval (root a) a.rootPolynomial = 0 := by
  cases a
  · norm_num [Side.rootPolynomial,E,QPoly.eval,map_ofNat]
    linear_combination rootJ
  · exact FirstPair.root_F

def elem (a : Side) (i j k l : ℤ) := FirstPair.coord (s a) (z a) i j k l

theorem norm (a : Side) (x : O a) :
    (Algebra.norm ℤ x : ℚ) = (x : K a).norm.norm := by
  rw [Algebra.coe_norm_int,← Algebra.norm_norm (S := S),
    Algebra.norm_quadraticAlgebra_apply,Algebra.norm_quadraticAlgebra_apply]

theorem trace (a : Side) (x : O a) :
    (Algebra.trace ℤ _ x : ℚ) = (x : K a).trace.trace := by
  rw [Algebra.coe_trace_int,← Algebra.trace_trace (S := S),
    Algebra.trace_quadraticAlgebra_apply,Algebra.trace_quadraticAlgebra_apply]

theorem s_sq (a : Side) : s a ^ 2 = 3 := by
  apply RingOfIntegers.ext
  cases a <;> decide +kernel

theorem z_sq_J : z .J ^ 2 = z .J + 2 + s .J := by
  apply RingOfIntegers.ext
  decide +kernel

theorem z_sq_B : z .B ^ 2 = z .B - 3 + 2*s .B := by
  apply RingOfIntegers.ext
  decide +kernel

theorem generates (a : Side) : IntermediateField.adjoin ℚ ({root a} : Set (K a)) = ⊤ := by
  cases a
  case B => exact FirstPair.root_generates
  let A := IntermediateField.adjoin ℚ ({root .J} : Set (K .J))
  have hz : root .J ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have hs : rad .J ∈ A := by
    rw [show rad .J = (root .J)^2 - root .J - 2 by decide +kernel]
    exact sub_mem (sub_mem (pow_mem hz 2) hz) (ofNat_mem _ 2)
  have hq (q : ℚ) : algebraMap S (K .J) (algebraMap ℚ S q) ∈ A := by
    rw [← IsScalarTower.algebraMap_apply]
    exact A.algebraMap_mem _
  have hS (u : S) : algebraMap S (K .J) u ∈ A := by
    have hu := QuadraticAlgebra.re_smul_add_im_smul u
    rw [Algebra.smul_def,Algebra.smul_def,mul_one] at hu
    rw [← hu,map_add,map_mul]
    exact add_mem (hq _) (mul_mem (hq _) hs)
  apply top_unique
  intro u _
  have hu := QuadraticAlgebra.re_smul_add_im_smul u
  rw [Algebra.smul_def,Algebra.smul_def,mul_one] at hu
  rw [← hu]
  exact add_mem (hS _) (mul_mem (hS _) hz)

end
end Seven.Descent.Global
