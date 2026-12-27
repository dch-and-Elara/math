import Descent.Coordinates
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.ComputeDegree

/-! Integral coordinates for the first two marked primes of tower.py, profiles(). -/

namespace Seven.Descent.FirstPair

open NumberField Polynomial Seven.Mumford

noncomputable section

abbrev S := QuadraticAlgebra ℚ 3 0
instance three_rat : Fact (¬ IsSquare (3 : ℚ)) := ⟨by decide +kernel⟩

def D : S := ⟨-3,2⟩

theorem no_root : ∀ r : S, r ^ 2 ≠ D + 1 * r := by
  intro r h
  have he : (2*r-1)^2 = 1+4*D := by linear_combination 4*h
  have hn := congrArg (QuadraticAlgebra.norm (R := ℚ)) he
  rw [map_pow,show (1+4*D).norm = -71 by decide +kernel] at hn
  exact (show (0:ℚ) ≤ -71 by rw [← hn]; exact sq_nonneg _).not_gt (by norm_num)

instance extension : Fact (∀ r : S, r^2 ≠ D + 1*r) := ⟨no_root⟩

abbrev K := QuadraticAlgebra S D 1
instance baseField : NumberField S := NumberField.of_module_finite ℚ S
instance quarticField : NumberField K := NumberField.of_module_finite S K

abbrev O := 𝓞 K

def root : K := ⟨0,1⟩
def radical : K := ⟨⟨0,1⟩,0⟩

theorem radical_sq : radical^2 = 3 := by decide +kernel
theorem root_sq : root^2 = root + 2*radical - 3 := by decide +kernel
theorem root_quartic : root^4-2*root^3+7*root^2-6*root-3 = 0 := by decide +kernel

theorem root_F : QPoly.eval root F = 0 := by
  norm_num [F,QPoly.eval,map_ofNat]
  linear_combination root_quartic

def s : O := ⟨radical, by
  refine ⟨X^2-C 3, monic_X_pow_sub_C _ (by decide), ?_⟩
  simpa [map_ofNat] using sub_eq_zero.mpr radical_sq⟩

def z : O := ⟨root, by
  let f : ℤ[X] := X^4 + (-2*X^3 + 7*X^2 - 6*X - 3)
  refine ⟨f, monic_X_pow_add (by compute_degree!), ?_⟩
  simp [f]
  linear_combination root_quartic⟩

theorem s_sq : s*s = 3 := by
  apply RingOfIntegers.ext
  change radical * radical = 3
  exact (sq _).symm.trans radical_sq

def coord {R : Type*} [CommRing R] (r t : R) (a b c d : ℤ) : R :=
  a + b*r + (c + d*r)*t

def atRoot := coord s z

def gammaP := atRoot (-10) (-16) 2 7
def gammaQ := atRoot 26 1 20 7
def mateP := atRoot (-8) (-9) (-2) (-7)
def mateQ := atRoot 46 8 (-20) (-7)
def y := s-2
def theta := atRoot 9 0 12 8

theorem gammaP_formula : 2*gammaP = 7*z^3-23*z^2+41*z-68 := by
  apply RingOfIntegers.ext
  change (2:K)*(coord radical root (-10) (-16) 2 7) = 7*root^3-23*root^2+41*root-68
  decide +kernel

theorem gammaQ_formula : 2*gammaQ = 7*z^3-6*z^2+60*z+55 := by
  apply RingOfIntegers.ext
  change (2:K)*(coord radical root 26 1 20 7) = 7*root^3-6*root^2+60*root+55
  decide +kernel

theorem y_formula : 2*y = z^2-z-1 := by
  apply RingOfIntegers.ext
  change (2:K)*(radical-2) = root^2-root-1
  decide +kernel

theorem theta_formula : theta = 4*z^3-4*z^2+24*z+9 := by
  apply RingOfIntegers.ext
  change coord radical root 9 0 12 8 = 4*root^3-4*root^2+24*root+9
  decide +kernel

theorem theta_eval : (theta : K) = QPoly.eval root thetaF := by
  rw [theta_formula]
  change 4*root^3-4*root^2+24*root+9 = QPoly.eval root thetaF
  norm_num [thetaF,QPoly.eval,map_ofNat]
  ring

theorem productP : gammaP*mateP = 797 := by
  apply RingOfIntegers.ext
  change coord radical root (-10) (-16) 2 7 * coord radical root (-8) (-9) (-2) (-7) = 797
  decide +kernel

theorem productQ : gammaQ*mateQ = 1181 := by
  apply RingOfIntegers.ext
  change coord radical root 26 1 20 7 * coord radical root 46 8 (-20) (-7) = 1181
  decide +kernel

theorem norm_formula (x : K) : Algebra.norm ℚ x = x.norm.norm := by
  rw [← Algebra.norm_norm (S := S), Algebra.norm_quadraticAlgebra_apply,
    Algebra.norm_quadraticAlgebra_apply]

theorem norm_gammaP : Algebra.norm ℚ (gammaP : K) = 797^2 := by
  rw [norm_formula]
  change (coord radical root (-10) (-16) 2 7).norm.norm = 797^2
  decide +kernel

theorem norm_gammaQ : Algebra.norm ℚ (gammaQ : K) = 1181^2 := by
  rw [norm_formula]
  change (coord radical root 26 1 20 7).norm.norm = 1181^2
  decide +kernel

theorem norm_mateP : Algebra.norm ℚ (mateP : K) = 797^2 := by
  rw [norm_formula]
  change (coord radical root (-8) (-9) (-2) (-7)).norm.norm = 797^2
  decide +kernel

theorem norm_mateQ : Algebra.norm ℚ (mateQ : K) = 1181^2 := by
  rw [norm_formula]
  change (coord radical root 46 8 (-20) (-7)).norm.norm = 1181^2
  decide +kernel

theorem norm_y : Algebra.norm ℚ (y : K) = 1 := by
  rw [norm_formula]
  change (radical-2).norm.norm = 1
  decide +kernel

theorem norm_theta : Algebra.norm ℚ (theta : K) = 297 := by
  rw [norm_formula]
  change (coord radical root 9 0 12 8).norm.norm = 297
  decide +kernel

end
end Seven.Descent.FirstPair
