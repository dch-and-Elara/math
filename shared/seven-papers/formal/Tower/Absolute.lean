import Tower.Subfields
import Mathlib.FieldTheory.Galois.Profinite

namespace Seven.Tower.Primes.Data
open Seven.Characters IntermediateField
noncomputable section
attribute [local instance] normNumberField normGalois
variable (F : Data) (n : ℕ)

abbrev Absolute := Gal(L/ℚ)

/-- Absolute Galois coordinates of the extension, with the Krull topology. -/
def rho (σ : Absolute) : Cube n := F.signature (σ.restrictNormal (F.K n))

theorem rho_mul (avoid : ¬ F.good 85121) (σ τ : Absolute) :
    F.rho n (σ*τ) = F.rho n σ + F.rho n τ := by
  change F.signature ((AlgEquiv.restrictNormalHom (F.K n)) (σ*τ)) = _
  rw [map_mul,F.signature_mul avoid]
  rfl

theorem rho_onto (avoid : ¬ F.good 85121) : Function.Surjective (F.rho n) := by
  intro a
  obtain ⟨g,rfl⟩ := (F.bij avoid n).2 a
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L g
  exact ⟨σ,rfl⟩

theorem rho_lc : IsLocallyConstant (F.rho n) := by
  intro U
  exact (InfiniteGalois.restrictNormalHom_continuous (F.K n)).isOpen_preimage
    (F.signature ⁻¹' U) (isOpen_discrete _)

theorem rho_equation (σ : Absolute) (a : Cube n) :
    σ (F.generator a).val = (entry a (F.rho n σ) : L) * (F.generator a).val := by
  have h := AlgEquiv.restrictNormal_apply (F.K n) σ (F.generator a)
  rw [F.gen_action] at h
  simpa [rho] using h.symm

theorem intermediate (avoid : ¬ F.good 85121) (E : IntermediateField ℚ (F.K n))
    (proper : E ≠ ⊤) :
    ∃ (e : Fin n) (π : Cube n →+ Cube e.val), Function.Surjective (π ∘ F.rho n) ∧
      ∀ σ : Absolute, π (F.rho n σ) = 0 ↔ ∀ x ∈ E, σ x.val = x.val := by
  obtain ⟨e,π,hp,hk⟩ := F.proper_quotient avoid E proper
  refine ⟨e,π,hp.comp (F.rho_onto n avoid),fun σ => ?_⟩
  rw [rho,hk,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have v := AlgEquiv.restrictNormal_apply (F.K n) σ x
    rw [h x hx] at v
    exact v.symm
  · intro h x hx
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_apply (F.K n) σ x).trans (h x hx)

end
#print axioms rho_onto
#print axioms rho_lc
#print axioms rho_equation
#print axioms intermediate
end Seven.Tower.Primes.Data
