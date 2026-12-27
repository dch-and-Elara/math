import Affine.BandProfile
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Order.Prod.Lex.Basic
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

variable {K R I : Type*} [Fintype K] [Fintype R] [Field K] [Field R] [Fintype I] [DecidableEq I]

lemma prime_projection (K : Type*) [Field K] [CharP K p] :
    ∃ L : K →+ ZMod p, Function.Surjective L := by
  let _ : Module (ZMod p) K := (ZMod.castHom (dvd_refl p) K : ZMod p →+* K).toModule
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero : (1:K) ≠ 0)
  exact ⟨u.toAddMonoidHom, fun y => ⟨y • (1:K), by
    change u _ = _
    rw [map_smul,hu,smul_eq_mul,mul_one]⟩⟩

lemma uniform_map {A B : Type*} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    (L : A →+ B) (hL : Function.Surjective L) (g : B → ℝ) :
    (𝔼 x, g (L x)) = 𝔼 y, g y := by
  have he (y : B) : (𝔼 x, g (L x + y)) = 𝔼 x, g (L x) := by
    obtain ⟨a,rfl⟩ := hL y
    exact Fintype.expect_equiv (Equiv.addRight a) _ _ fun x => by simp
  have hh (x : A) : (𝔼 y, g (L x + y)) = 𝔼 y, g y :=
    Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 y, 𝔼 x, g (L x + y) := by simp [he]
    _ = _ := by rw [expect_comm]; simp [hh]

lemma lifted_energy (L : K →+ R) (hL : Function.Surjective L) (f : (I → R) → ℝ)
    (S : Finset I) : energy S (fun x => f (L ∘ x)) = energy S f := by
  let P : (I → K) →+ (I → R) := {
    toFun := fun x => L ∘ x
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp }
  have hp : Function.Surjective P := by
    intro x
    choose y hy using fun i => hL (x i)
    exact ⟨y,funext hy⟩
  have he (x y : I → K) : L ∘ splice S x y = splice S (P x) (P y) := by
    ext i
    by_cases h : i ∈ S <;> simp [P,splice,h]
  have hh (x : I → K) :
      posterior S (fun u => f (L ∘ u)) x = posterior S f (P x) := by
    rw [posterior_splice,posterior_splice]
    simp_rw [he]
    exact uniform_map P hp (fun y => f (splice S (P x) y))
  simp only [energy,revealEval,hh]
  exact uniform_map P hp (fun x => (posterior S f x)^2)

theorem lifted_moment (L : K →+ R) (hL : Function.Surjective L) (f : (I → R) → ℝ)
    (α : ℝ) : degreeMoment α (fun x => f (L ∘ x)) = degreeMoment α f := by
  have hw : supportMass f = supportMass (fun x : I → K => f (L ∘ x)) :=
    unique_supportMass _ _ (fun J => (lifted_energy L hL f J).trans (sum_supportMass J f).symm)
  rw [degreeMoment,degreeMoment,hw]

lemma common_order (b : K → ℝ) (hb : BoolValued b) :
    ∃ O : LinearOrder K, OrderedCoordinates (fun _ => O) (majority b) := by
  let e := Fintype.equivFin K
  let v : K → ℝ ×ₗ Fin (Fintype.card K) := fun x => toLex (b x, e x)
  have hv : Function.Injective v := fun x y h =>
    e.injective (congrArg (fun z => (ofLex z).2) h)
  let O := LinearOrder.lift' v hv
  have hmono : @Monotone K ℝ O.toPreorder _ b := by
    intro x y h
    change toLex (b x,e x) ≤ toLex (b y,e y) at h
    rcases Prod.Lex.toLex_le_toLex.mp h with hh|hh
    · exact hh.le
    exact hh.1.le
  have hpos (x y : K) : 0 ≤ b x+b y-2*b x*b y := by
    rcases hb x with hx|hx <;> rcases hb y with hy|hy <;> norm_num [hx,hy]
  refine ⟨O,?_⟩
  intro i x y z hyz
  have hle := sub_nonneg.mpr (hmono hyz)
  fin_cases i <;> simp [majority,vote,Function.update] <;>
    first
    | nlinarith only [mul_nonneg hle (hpos (x 1) (x 2))]
    | nlinarith only [mul_nonneg hle (hpos (x 0) (x 2))]
    | nlinarith only [mul_nonneg hle (hpos (x 0) (x 1))]

def Counter (K : Type*) [Fintype K] [Field K] (α : ℝ) :=
  ∃ (O : LinearOrder K) (f : (Fin 3 → K) → ℝ) (A : Matrix (Fin 3) (Fin 3) K),
    BoolValued f ∧ OrderedCoordinates (fun _ => O) f ∧ IsUnit A.det ∧
      degreeMoment α (f ∘ affineMap A 0) < degreeMoment α f

lemma transfer (L : K →+ R) (hL : Function.Surjective L)
    (b : R → ℝ) (hb : BoolValued b) {α : ℝ}
    (A : Matrix (Fin 3) (Fin 3) K) (M : Matrix (Fin 3) (Fin 3) R)
    (hA : IsUnit A.det) (he : ∀ x, L ∘ affineMap A 0 x = affineMap M 0 (L ∘ x))
    (h : degreeMoment α (majority b ∘ affineMap M 0) < degreeMoment α (majority b)) :
    Counter K α := by
  have hb' : BoolValued (b ∘ L) := fun x => hb _
  obtain ⟨O,ho⟩ := common_order (b ∘ L) hb'
  refine ⟨O,majority (b ∘ L),A,vote_bit _ hb',ho,hA,?_⟩
  have hg : majority (b ∘ L) ∘ affineMap A 0 =
      (fun x => (majority b ∘ affineMap M 0) (L ∘ x)) := by
    funext x
    exact congrArg (majority b) (he x)
  rw [hg,lifted_moment L hL]
  exact h.trans_eq (lifted_moment L hL (majority b) α).symm

#print axioms transfer
#print axioms prime_projection
end
end Affine.FiniteAlphabet.High
