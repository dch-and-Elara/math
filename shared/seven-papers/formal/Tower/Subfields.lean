import Tower.NormPlaces
import Tower.AllProper
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Seven.Tower.Primes.Data
open Seven.Characters IntermediateField
noncomputable section
attribute [local instance] normNumberField normGalois

lemma quotient_cube {n : ℕ} (H : AddSubgroup (Cube n)) (nontriv : ∃ a ∈ H, a ≠ 0) :
    ∃ (e : Fin n) (π : Cube n →+ Cube e.val), Function.Surjective π ∧
      ∀ x, π x = 0 ↔ x ∈ H := by
  let W := AddSubgroup.toZModSubmodule 2 H
  let d := Module.finrank (ZMod 2) (Cube n ⧸ W)
  have hd : d < n := by
    obtain ⟨a,ha,hne⟩ := nontriv
    have hn : Nontrivial W := ⟨⟨⟨a,ha⟩,0,fun he => hne (congrArg Subtype.val he)⟩⟩
    have hp : 0 < Module.finrank (ZMod 2) W := Module.finrank_pos
    have h := W.finrank_quotient_add_finrank
    have hc : Module.finrank (ZMod 2) (Cube n) = n := by
      simp [Cube,Seven.Characters.Bit]
    rw [hc] at h
    unfold d
    omega
  let b := (Module.finBasis (ZMod 2) (Cube n ⧸ W)).equivFun
  refine ⟨⟨d,hd⟩,(b.toLinearMap.comp W.mkQ).toAddMonoidHom,
    b.surjective.comp W.mkQ_surjective,?_⟩
  intro x
  change b (W.mkQ x) = 0 ↔ x ∈ W
  rw [map_eq_zero_iff _ b.injective]
  exact Submodule.Quotient.mk_eq_zero W

variable (F : Data) {n : ℕ}

theorem proper_quotient (avoid : ¬ F.good 85121) (E : IntermediateField ℚ (F.K n))
    (proper : E ≠ ⊤) :
    ∃ (e : Fin n) (π : Cube n →+ Cube e.val), Function.Surjective π ∧
      ∀ σ : Gal(F.K n/ℚ), π (F.signature σ) = 0 ↔ σ ∈ E.fixingSubgroup := by
  let b := F.galoisCube avoid n
  let W : AddSubgroup (Cube n) := (E.fixingSubgroup.map b.toMonoidHom).toAddSubgroup
  have hw (σ : Gal(F.K n/ℚ)) : F.signature σ ∈ W ↔ σ ∈ E.fixingSubgroup := by
    change b σ ∈ E.fixingSubgroup.map b.toMonoidHom ↔ _
    constructor
    · rintro ⟨τ,ht,he⟩
      have : τ = σ := b.injective he
      exact this ▸ ht
    · exact fun h => ⟨σ,h,rfl⟩
  have hE : E.fixingSubgroup ≠ ⊥ := by
    intro h
    apply proper
    rw [← IsGalois.fixedField_fixingSubgroup E,h,fixedField_bot]
  have ex : ∃ σ ∈ E.fixingSubgroup, σ ≠ 1 := by
    by_contra! hx
    exact hE (eq_bot_iff.mpr fun σ hσ => Subgroup.mem_bot.mpr (hx σ hσ))
  obtain ⟨σ,hσ,hne⟩ := ex
  have hn : F.signature σ ≠ 0 := by
    intro hh
    apply hne
    apply b.injective
    rw [map_one]
    exact hh
  obtain ⟨e,π,hp,hk⟩ := quotient_cube W ⟨_,(hw σ).mpr hσ,hn⟩
  exact ⟨e,π,hp,fun τ => (hk _).trans (hw τ)⟩

end
#print axioms proper_quotient
end Seven.Tower.Primes.Data
