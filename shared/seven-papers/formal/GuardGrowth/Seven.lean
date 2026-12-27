import GuardGrowth.Small
import GuardGrowth.Stationary
import OddCycle.Equalize

namespace Width.GuardGrowth

open scoped Classical Matrix

def seven (a b : Fin 7) := a = b ∨ b = a+1 ∨ a = b+1

theorem alpha_seven : alphabetAlpha seven = 3 := by
  have hu : ∀ I : Finset (Fin 7), Independent (alphabetRelation seven) I → I.card ≤ 3 := by
    intro I h
    let f (p : I × Bool) : Fin 7 := if p.2 then p.1.val + 1 else p.1.val
    have hs (a b : I) : a.val + 1 ≠ b.val := by
      intro he
      have hn : ∀ x : Fin 7, x+1 ≠ x := by decide
      exact h _ a.property _ b.property ⟨fun hab => hn a.val (he.trans hab.symm),
        Or.inr (Or.inl he.symm)⟩
    have hinj : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨c,d⟩ he
      cases b <;> cases d <;> simp only [f,Bool.false_eq_true,ite_false,ite_true] at he
      · exact Prod.ext (Subtype.ext he) rfl
      · exact (hs c a he.symm).elim
      · exact (hs a c he).elim
      · exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl
    have hc := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin] at hc
    omega
  have hl : Independent (alphabetRelation seven) {0,2,4} := by
    unfold Independent alphabetRelation seven
    decide
  apply le_antisymm
  · obtain ⟨I,_,hI,he⟩ := alphabetAlpha_attained 0 seven
    rw [he]
    exact_mod_cast hu I hI
  · have h := independent_le_alpha (fun _ => 1) hl
    have he : ({0,2,4} : Finset (Fin 7)).card = 3 := by decide
    simp only [Finset.sum_const,nsmul_eq_mul,he,Nat.cast_ofNat,mul_one] at h
    exact h

theorem seven_refl : ∀ a, seven a a := fun _ => Or.inl rfl

theorem seven_symm : ∀ a b, seven a b → seven b a := by unfold seven; decide

universe u
variable {S : Type u} [Fintype S]

theorem seven_width_four (WPG : WeightedPerfectTheorem.{u}) (SPG : StrongPerfectTheorem.{u})
    (s : S) (hw : Fintype.card S ≤ 4) (n : ℕ) : codeMax seven s n = 3^n := by
  have h := width_four_exact WPG SPG s 0 seven_refl seven_symm hw n
  rw [alpha_seven] at h
  exact_mod_cast h

theorem seven_no_finiteness (s : S) (PF : PerronFrobenius (GuardNode seven s × S))
    (he : upperRate (codeMax seven s) = OddCycle.tau 7)
    (f : ℕ → GuardLetter seven s) {n : ℕ} (hn : 0 < n) :
    radius (matrixWord (fun i => (f i).lifted) n) ^ (n : ℝ)⁻¹ ≠ upperRate (codeMax seven s) :=
  no_finiteness_at_theta s PF (OddCycle.tau_pos le_rfl)
    (OddCycle.conjugateAbove le_rfl ⟨3,rfl⟩) he f hn

theorem seven_stationary [DecidableEq S] (PF : PerronFrobenius S)
    {H : Type*} [Fintype H] (v : Fin 7 → H → ℝ) (h : H → ℝ)
    (hunit : ∀ a, v a ⬝ᵥ v a = 1) (hh : h ⬝ᵥ h = 1)
    (horth : ∀ a b, ¬ seven a b → v a ⬝ᵥ v b = 0)
    (hoverlap : ∀ a, (OddCycle.tau 7)⁻¹ ≤ (h ⬝ᵥ v a)^2) :
    ∃ B : ℝ, B < OddCycle.tau 7 ∧ ∀ (e : Template (Fin 7) S) (s t : S),
      ConnectedAt (templateMatrix e) s t →
      (∀ n, Code seven (templateEdges (fun _ => e)) n s t) → fixedRate e s t ≤ B :=
  fixed_uniform PF (AlphabetRepresentation.equalize (OddCycle.tau_pos le_rfl)
    v h hunit hh horth hoverlap) (OddCycle.tau_pos le_rfl) seven_refl
    (OddCycle.conjugateAbove le_rfl ⟨3,rfl⟩)

#print axioms alpha_seven
#print axioms seven_width_four
#print axioms seven_no_finiteness
#print axioms seven_stationary

end Width.GuardGrowth
