import Affine.FirstLevel

namespace Affine.FiniteAlphabet

/-- Every nonzero additive translation of a prime field generates the entire alphabet. -/
theorem prime_translation_transitive {p : ℕ} [Fact p.Prime] (d : ZMod p) (hd : d ≠ 0)
    (a b : ZMod p) : ∃ n : ℕ, a + n • d = b := by
  refine ⟨((b - a) / d).val, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd]
  ring

def TranslationAperiodic (α : Type*) [AddGroup α] (ord : LinearOrder α) : Prop :=
  ∀ U : Set α, U.Nonempty → U ≠ Set.univ →
    (∀ a b, a ∈ U → @LE.le α ord.toLE a b → b ∈ U) →
    ∀ d, (∀ a ∈ U, a + d ∈ U) → d = 0

theorem prime_order_aperiodic {p : ℕ} [Fact p.Prime] (ord : LinearOrder (ZMod p)) :
    TranslationAperiodic (ZMod p) ord := by
  intro U hn hproper _ d hstable
  by_contra hd
  obtain ⟨a,ha⟩ := hn
  apply hproper
  apply Set.eq_univ_of_forall
  intro b
  obtain ⟨n,rfl⟩ := prime_translation_transitive d hd a b
  induction n with
  | zero => simpa using ha
  | succ n ih => simpa [succ_nsmul', add_assoc, add_mul] using hstable _ ih

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.prime_order_aperiodic
