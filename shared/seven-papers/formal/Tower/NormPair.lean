import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Index

namespace Seven.Tower.Norm
noncomputable section

variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

/-- Finite perfect pairings in character form, with the norm on the
first argument and restriction on the second. -/
structure Duality (N : T →+ S) (R : S →+ T) where
  lower : S ≃+ AddChar S ℂ
  upper : T ≃+ AddChar T ℂ
  adjoint : ∀ y x, lower (N y) x = upper y (R x)

namespace Duality
variable {N : T →+ S} {R : S →+ T} (B : Duality N R)

theorem norm_zero (y : T) : N y = 0 ↔ ∀ x, B.upper y (R x) = 1 := by
  simp_rw [← B.adjoint]
  rw [← AddChar.eq_zero_iff, ← map_zero B.lower, B.lower.injective.eq_iff]

/-- The norm kernel is the character group of the restriction cokernel. -/
def descend (t : N.ker) : AddChar (T ⧸ R.range) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift R.range (B.upper t).toAddMonoidHom (by
      rintro _ ⟨x,rfl⟩
      exact (B.norm_zero _).mp t.property x))

theorem descend_bijective : Function.Bijective B.descend := by
  constructor
  · intro t u h
    apply Subtype.ext
    apply B.upper.injective
    ext x
    exact DFunLike.congr_fun h (QuotientAddGroup.mk' R.range x)
  · intro χ
    obtain ⟨t,ht⟩ := B.upper.surjective (χ.compAddMonoidHom (QuotientAddGroup.mk' R.range))
    have hn : N t = 0 := by
      apply (B.norm_zero t).mpr
      intro x
      rw [ht]
      change χ (QuotientAddGroup.mk' R.range (R x)) = 1
      rw [show QuotientAddGroup.mk' R.range (R x) = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩,χ.map_zero_eq_one]
    refine ⟨⟨t,hn⟩,?_⟩
    ext q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective R.range q
    exact DFunLike.congr_fun ht x

include B in
theorem kernel_ratio [Finite T] [Finite S] :
    Nat.card N.ker * Nat.card S = Nat.card R.ker * Nat.card T := by
  let _ := Fintype.ofFinite (T ⧸ R.range)
  have hc : Nat.card N.ker = Nat.card (T ⧸ R.range) := by
    rw [Nat.card_congr (Equiv.ofBijective _ B.descend_bijective),
      Nat.card_eq_fintype_card,AddChar.card_eq,Nat.card_eq_fintype_card]
  rw [hc,← AddSubgroup.card_ker_mul_card_range R,
    R.range.card_eq_card_quotient_mul_card_addSubgroup]
  ac_rfl

/-- Double annihilator argument, including the reverse containment. -/
theorem image_eq_perp [Finite S] [Finite T] (s : S) :
    s ∈ N.range ↔ ∀ r ∈ R.ker, B.lower s r = 1 := by
  constructor
  · rintro ⟨y,rfl⟩ r hr
    rw [B.adjoint,AddMonoidHom.mem_ker.mp hr,AddChar.map_zero_eq_one]
  · intro h
    by_contra hn
    have hq : QuotientAddGroup.mk' N.range s ≠ 0 := mt (QuotientAddGroup.eq_zero_iff _).mp hn
    obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr hq
    let ψ := χ.compAddMonoidHom (QuotientAddGroup.mk' N.range)
    have hr : ∃ r : S, ∀ x, B.lower x r = ψ x := by
      let dualχ := ψ.compAddMonoidHom B.lower.symm.toAddMonoidHom
      obtain ⟨r,hr⟩ := AddChar.doubleDualEmb_bijective.surjective dualχ
      refine ⟨r,fun x => ?_⟩
      have ht := DFunLike.congr_fun hr (B.lower x)
      change B.lower x r = ψ (B.lower.symm (B.lower x)) at ht
      simpa using ht
    obtain ⟨r,hr⟩ := hr
    have h0 : R r = 0 := by
      apply AddChar.forall_apply_eq_zero.mp
      intro φ
      obtain ⟨y,rfl⟩ := B.upper.surjective φ
      rw [← B.adjoint,hr]
      change χ (QuotientAddGroup.mk' N.range (N y)) = 1
      rw [show QuotientAddGroup.mk' N.range (N y) = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩,χ.map_zero_eq_one]
    exact hχ ((hr s).symm.trans (h r h0))

theorem twice_image [Finite S] [Finite T] (comp : ∀ y, R (N y) = y + y) (t : T) :
    (∃ y, y + y = t) ↔ ∃ s, (∀ r ∈ R.ker, B.lower s r = 1) ∧ R s = t := by
  simp_rw [← B.image_eq_perp]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,comp y⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨y,(comp y).symm⟩

end Duality
end
#print axioms Duality.kernel_ratio
#print axioms Duality.twice_image
end Seven.Tower.Norm
