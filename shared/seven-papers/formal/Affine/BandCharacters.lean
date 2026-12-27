import Affine.BandInterval
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]

def coeff (f : G → ℝ) (ψ : AddChar G ℂ) := 𝔼 x, (f x : ℂ) * ψ x
def mass (f : G → ℝ) (ψ : AddChar G ℂ) := Complex.normSq (coeff f ψ)

lemma shifted (f : G → ℝ) (ψ : AddChar G ℂ) (t : G) :
    coeff (fun x => f (x+t)) ψ = ψ (-t) * coeff f ψ := by
  unfold coeff
  rw [mul_expect]
  apply Fintype.expect_equiv (Equiv.addRight t)
  intro x
  change _ = _ * ((f (x+t) : ℂ) * ψ (x+t))
  rw [mul_left_comm,← AddChar.map_add_eq_mul,show -t+(x+t) = x by abel]

lemma overlap_coeff (f : G → ℝ) (ψ : AddChar G ℂ) :
    coeff (overlap f) ψ = (mass f ψ : ℂ) := by
  have he (x : G) : (𝔼 t, ((f x : ℂ) * f (x+t)) * ψ t) =
      ((f x : ℂ) * ψ (-x)) * coeff f ψ := by
    simp_rw [mul_assoc,← mul_expect]
    rw [← shifted]
    simp [coeff,add_comm]
  simp only [coeff,overlap,Complex.ofReal_expect,Complex.ofReal_mul,expect_mul]
  rw [expect_comm]
  simp_rw [he,← expect_mul]
  rw [mass,Complex.normSq_eq_conj_mul_self]
  congr 1
  simp [coeff,map_expect,AddChar.map_neg_eq_conj]

lemma sum_coeff (f : G → ℝ) : (∑ ψ, coeff f ψ) = f 0 := by
  classical
  unfold coeff
  rw [← expect_sum_comm]
  simp_rw [← mul_sum,AddChar.sum_apply_eq_ite]
  rw [Fintype.expect_eq_sum_div_card,sum_eq_single 0]
  · simp
  · intro x _ hx; simp [hx]
  · simp

lemma char_parseval (f : G → ℝ) : ∑ ψ, mass f ψ = 𝔼 x, (f x)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← overlap_coeff]
  rw [sum_coeff]
  simp [overlap,sq]

lemma fourth (f : G → ℝ) : ∑ ψ, mass f ψ ^ 2 = 𝔼 x, (overlap f x)^2 := by
  rw [← char_parseval (overlap f)]
  apply sum_congr rfl
  intro ψ _
  change _ = Complex.normSq (coeff _ _)
  rw [overlap_coeff,Complex.normSq_ofReal,sq]

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [Field K]

open scoped Classical in
def charSites (ψ : AddChar (I → K) ℂ) : Finset I :=
  univ.filter fun i => ∃ a : K, ψ (Pi.single i a) ≠ 1

lemma restrict_iff (ψ : AddChar (I → K) ℂ) (S : Finset I) :
    charSites ψ ⊆ S ↔ ∀ x : I → K, (∀ i ∈ S, x i = 0) → ψ x = 1 := by
  classical
  constructor
  · intro hs x hx
    have he (i : I) : ψ (Pi.single i (x i)) = 1 := by
      by_contra hn
      have h := hx i (hs (mem_filter.mpr ⟨mem_univ _,_,hn⟩))
      simp [h] at hn
    have ht (J : Finset I) : ψ (∑ i ∈ J, Pi.single i (x i)) = 1 := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert i J hi ih => rw [sum_insert hi,AddChar.map_add_eq_mul,he,ih,one_mul]
    have hu : ∑ i, Pi.single i (x i) = x := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    simpa only [hu] using ht univ
  intro h i hi
  obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
  by_contra hn
  exact ha (h _ fun j hj => Pi.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction) _)

lemma posterior_char (S : Finset I) (f : (I → K) → ℝ) (ψ : AddChar (I → K) ℂ) :
    coeff (posterior S f) ψ = if charSites ψ ⊆ S then coeff f ψ else 0 := by
  classical
  by_cases hs : charSites ψ ⊆ S
  · rw [ite_eq_left hs]
    let z (y : I → K) := splice S 0 y
    have hp (x : I → K) : posterior S f x = 𝔼 y, f (x+z y) := by
      rw [posterior_splice]
      symm
      apply Fintype.expect_equiv (Equiv.addLeft x)
      intro y
      congr 1
      ext i
      by_cases hi : i ∈ S <;> simp [z,splice,hi]
    have hh (y : I → K) : coeff (fun x => f (x+z y)) ψ = coeff f ψ := by
      rw [shifted,(restrict_iff _ _).mp hs _ (fun i hi => by simp [z,splice,hi]),one_mul]
    simp only [coeff,hp,Complex.ofReal_expect,expect_mul]
    rw [expect_comm]
    exact (expect_congr rfl (fun y _ => hh y)).trans (Fintype.expect_const _)
  rw [ite_eq_right hs]
  rw [restrict_iff] at hs
  push Not at hs
  obtain ⟨t,ht,hn⟩ := hs
  have he : (fun x => posterior S f (x + -t)) = posterior S f := by
    funext x
    rw [posterior_splice,posterior_splice]
    apply expect_congr rfl
    intro y _
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [splice,hi,ht]
  have hm := shifted (posterior S f) ψ (-t)
  rw [he,neg_neg] at hm
  exact (mul_eq_zero.mp (show (ψ t-1)*coeff (posterior S f) ψ = 0 by
    rw [sub_mul,one_mul,← hm,sub_self])).resolve_left (sub_ne_zero.mpr hn)

lemma support_char (f : (I → K) → ℝ) :
    (fun S => ∑ ψ, if charSites ψ = S then mass f ψ else 0) = supportMass f := by
  apply unique_supportMass
  intro J
  change (𝔼 x, (posterior J f x)^2) = _
  rw [← char_parseval,sum_comm]
  apply sum_congr rfl
  intro ψ _
  by_cases h : charSites ψ ⊆ J <;> simp [mass,posterior_char,h]

theorem moment_char (f : (I → K) → ℝ) (α : ℝ) :
    degreeMoment α f = ∑ ψ, ((charSites ψ).card : ℝ)^α * mass f ψ := by
  rw [degreeMoment, Spectral.moment, ← support_char]
  simp only [mul_sum]
  rw [sum_comm]
  simp

#print axioms moment_char
#print axioms fourth
end
end Affine.FiniteAlphabet.High
