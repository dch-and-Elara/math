import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Tower.Seed

namespace Seven.Tower.Seed
open Polynomial PadicInt
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma aeval_int {R : Type} [CommRing R] (f : ℤ[X]) (a : ℤ) :
    aeval (a : R) f = (↑(f.eval a) : R) := by
  rw [aeval_def]
  exact eval₂_at_apply (algebraMap ℤ R) a

lemma toZMod_eq_zero (x : ℤ_[p]) : (PadicInt.toZMod x = 0) ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

theorem lift_root (f : ℤ[X]) (a : ℤ)
    (h : f.eval a % p = 0) (hd : f.derivative.eval a % p ≠ 0) :
    ∃ z : ℤ_[p], aeval z f = 0 ∧ PadicInt.toZMod z = (a : ZMod p) := by
  have hm : ‖aeval (a : ℤ_[p]) f‖ < 1 := by
    rw [aeval_int,PadicInt.norm_int_lt_one_iff_dvd,Int.dvd_iff_emod_eq_zero]
    exact h
  have hd' : ‖aeval (a : ℤ_[p]) f.derivative‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [aeval_int,PadicInt.norm_int_lt_one_iff_dvd,Int.dvd_iff_emod_eq_zero]
    exact hd
  obtain ⟨z,hz,he,_⟩ := hensels_lemma (F:=f) (a := (a : ℤ_[p])) (by rw [hd',one_pow]; exact hm)
  rw [hd',← toZMod_eq_zero,map_sub,map_intCast,sub_eq_zero] at he
  exact ⟨z,hz,he⟩

lemma reduction (f : ℤ[X]) {a : ℤ} {z : ℤ_[p]} (h : PadicInt.toZMod z = (a : ZMod p)) :
    PadicInt.toZMod (aeval z f) = (↑(f.eval a) : ZMod p) := by
  let g : ℤ_[p] →ₐ[ℤ] ZMod p := PadicInt.toZMod.toIntAlgHom
  change g (aeval z f) = _
  have hg : g z = (a : ZMod p) := h
  rw [← aeval_algHom_apply,hg,aeval_int]

def ResidueNonSquare (y : ℤ_[p]) (d : ℤ) : Prop :=
    ‖(d : ℤ_[p])‖ = 1 ∧ ∀ t : ℤ_[p], (d : ℤ_[p])*t^2 ≠ y

lemma nonsquare_lift (f : ℤ[X]) {a v d : ℤ} {z : ℤ_[p]}
    (h : PadicInt.toZMod z = (a : ZMod p))
    (hd : d % p ≠ 0) (hv : (f.eval a - v*d) % p = 0)
    (hs : ¬IsSquare (v : ZMod p)) : ResidueNonSquare (aeval z f) d := by
  have hu : (d : ZMod p) ≠ 0 := by
    rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
  have hv' : (↑(f.eval a) : ZMod p) = (v:ZMod p)*d := by
    rw [← sub_eq_zero,← Int.cast_mul,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.dvd_iff_emod_eq_zero]
    exact hv
  constructor
  · apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,PadicInt.norm_int_lt_one_iff_dvd,Int.dvd_iff_emod_eq_zero]
    exact hd
  · intro t e
    have he := congrArg PadicInt.toZMod e
    rw [map_mul,map_pow,map_intCast,reduction f h,hv',mul_comm (v:ZMod p)] at he
    exact hs ⟨_, (mul_left_cancel₀ hu he).symm.trans (pow_two _)⟩
end
#print axioms lift_root
#print axioms nonsquare_lift
end Seven.Tower.Seed
