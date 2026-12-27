import Tower.Prescription
import Descent.FirstPairField

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes.Data
open Seven.Descent.FirstPair
noncomputable section

def other : S := ⟨-11,-8⟩

lemma other_nonsquare (x : S) (h : x^2 = other) : False := by
  have hn := congrArg (QuadraticAlgebra.norm (R := ℚ)) h
  rw [map_pow,show other.norm = -71 by decide +kernel] at hn
  exact (show (0:ℚ) ≤ -71 by rw [← hn]; exact sq_nonneg _).not_gt (by norm_num)

lemma negative (x : S) (h : x^2 = -71) : False := by
  have hh := congrArg (fun y : S => y.re) h
  rw [pow_two] at hh
  change x.re*x.re + 3*x.im*x.im = _ at hh
  rw [show (-71 : S).re = -71 by decide +kernel] at hh
  nlinarith [sq_nonneg x.re,sq_nonneg x.im]

lemma outside (x : K) (h : x^2 = (⟨other,0⟩ : K)) : False := by
  have hr := congrArg (fun y : K => y.re) h
  have hi := congrArg (fun y : K => y.im) h
  rw [pow_two] at hr hi
  change x.re*x.re + D*x.im*x.im = other at hr
  change x.re*x.im + x.im*x.re + 1*x.im*x.im = 0 at hi
  have e : x.im*(2*x.re+x.im) = 0 := by linear_combination hi
  rcases mul_eq_zero.mp e with h0|h0
  · apply other_nonsquare x.re
    rw [h0] at hr
    linear_combination hr
  · have hh : (x.im)^2*(1+4*D) = 4*other := by
      linear_combination 4*hr + (x.im-2*x.re)*h0
    apply negative (x.im*(1+4*D)/2)
    have ht : other*(1+4*D) = -71 := by decide +kernel
    linear_combination (1+4*D)/4*hh + ht

variable (ι : K →ₐ[ℚ] L) (σ : Aut)

/-- The nontrivial element over the first quartic field exchanges
the two conjugate roots of the other quadratic block. -/
theorem transposition (flip : σ (ι Seven.Descent.FirstPair.radical) = -ι Seven.Descent.FirstPair.radical) :
    ∃ τ : Aut, (∀ x : K, τ (ι x) = ι x) ∧
      τ (σ (ι root)) = 1 - σ (ι root) := by
  let b := 2*σ (ι root)-1
  have hs : b^2 = ι (⟨other,0⟩ : K) := by
    have hh : (2*root-1)^2 = -11+8*Seven.Descent.FirstPair.radical := by decide +kernel
    have ho : (⟨other,0⟩ : K) = -11-8*Seven.Descent.FirstPair.radical := by decide +kernel
    unfold b
    rw [← map_ofNat σ 2, ← map_mul,← map_one σ, ← map_sub, ← map_pow,← map_ofNat ι 2,
      ← map_mul,← map_one ι,← map_sub,← map_pow,hh,ho]
    simp [flip,sub_eq_add_neg,map_ofNat]
  have no : b ∉ ι.fieldRange := by
    rintro ⟨x,hx⟩
    change ι x = b at hx
    apply outside x
    apply (show Function.Injective ι from ι.injective)
    rw [map_pow,hx,hs]
  rw [← InfiniteGalois.fixedField_fixingSubgroup ι.fieldRange,mem_fixedField_iff] at no
  push Not at no
  obtain ⟨τ,ht,move⟩ := no
  have hfix (x : K) : τ (ι x) = ι x :=
    (mem_fixingSubgroup_iff _ _).mp ht _ ⟨x,rfl⟩
  have e : τ b ^ 2 = b^2 := by rw [← map_pow,hs,hfix]
  have hm := (eq_or_eq_neg_of_sq_eq_sq _ _ e).resolve_left move
  unfold b at hm
  rw [map_sub,map_mul,map_ofNat,map_one] at hm
  exact ⟨τ,hfix,by linear_combination hm/2⟩

#print axioms transposition
end
end Seven.Tower.SignAction
