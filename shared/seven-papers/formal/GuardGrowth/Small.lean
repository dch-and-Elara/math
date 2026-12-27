import GuardGrowth.PerfectCode
import GuardGrowth.Rates
import Width.Nondeterministic

namespace Width.GuardGrowth

open scoped Classical BigOperators Matrix

universe u v
variable {A : Type u} {S : Type v} [Fintype A] [Fintype S] {r : A → A → Prop}

theorem alphabetAlpha_ge_one (a : A) (r : A → A → Prop) : 1 ≤ alphabetAlpha r := by
  have h : Independent (alphabetRelation r) {a} := by simp [Independent,alphabetRelation]
  simpa [alphabetAlpha] using independent_le_alpha (fun _ => 1) h

theorem alphabetAlpha_attained (a : A) (r : A → A → Prop) :
    ∃ I : Finset A, I.Nonempty ∧ Independent (alphabetRelation r) I ∧
      alphabetAlpha r = (I.card : ℝ) := by
  obtain ⟨I,hI,he⟩ := exists_alpha (alphabetRelation r) (fun _ => 1)
  have he' : alphabetAlpha r = (I.card : ℝ) := by simpa [alphabetAlpha] using he
  refine ⟨I,?_,hI,he'⟩
  have h := alphabetAlpha_ge_one a r
  rw [he'] at h
  exact Finset.card_pos.mp (by exact_mod_cast h)

theorem alphabetAlpha_le {H : Type*} [Fintype H] {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ) : alphabetAlpha r ≤ τ := by
  obtain ⟨I,hI,he⟩ := exists_alpha (alphabetRelation r) (fun _ => 1)
  have hb := bessel Rep.handle (fun a : I => Rep.vector a.val) (fun a => Rep.unit _)
    (fun a b h => Rep.orthogonal _ _ (fun hc =>
      hI _ a.property _ b.property ⟨fun he => h (Subtype.ext he),hc⟩))
  simp only [Rep.overlap,Rep.handle_unit,Finset.sum_const, Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul] at hb
  have h : (I.card : ℝ) ≤ τ :=
    (div_le_iff₀ hτ).mp (by simpa [div_eq_mul_inv] using hb) |>.trans_eq (one_mul _)
  simpa [alphabetAlpha,he] using h

/-- Product code with one active name, embedded in any ambient state set. -/
theorem product_code (s : S) (a : A) (hr : ∀ a, r a a) (n : ℕ) :
    ∃ E : Edges A S, Trimmed E s s n ∧ Code r E n s s ∧
      (∀ i u b v w, E i u b v → E i u b w → v = w) ∧
      (Fintype.card (AcceptedWord E n s s) : ℝ) = alphabetAlpha r ^ n := by
  obtain ⟨I,⟨b,hb⟩,hI,he⟩ := alphabetAlpha_attained a r
  let E : Edges A S := fun _ u c v => u = s ∧ c ∈ I ∧ v = s
  have ht (i : ℕ) (u : S) (c : A) (v : S) :
      (u,c,v) ∈ encodeTemplate E i ↔ u = s ∧ c ∈ I ∧ v = s := by simp [encodeTemplate,E]
  have R : Run r s s n (fun _ => initial s) (encodeTemplate E) := by
    refine ⟨rfl,rfl,fun i _ => ⟨?_,?_,?_,?_,fun _ => Finset.notMem_empty _⟩⟩
    · exact fun h => Finset.mem_singleton.mpr ((ht _ _ _ _).mp h).1
    · intro u hu
      exact ⟨b,s,(ht _ _ _ _).mpr ⟨Finset.mem_singleton.mp hu,hb,rfl⟩⟩
    · intro x
      exact ⟨fun hx => ⟨s,b,(ht _ _ _ _).mpr ⟨rfl,hb,Finset.mem_singleton.mp hx⟩⟩,
        fun ⟨_,_,h⟩ => Finset.mem_singleton.mpr ((ht _ _ _ _).mp h).2.2⟩
    · intro x y
      simp only [Finset.notMem_empty, false_or, false_iff]
      rintro ⟨u,v,c,d,hc,hd,hconf,_,hne⟩
      obtain ⟨_,hci,hx⟩ := (ht _ _ _ _).mp hc
      obtain ⟨_,hdi,hy⟩ := (ht _ _ _ _).mp hd
      exact hI c hci d hdi ⟨fun h => hne (Prod.ext h (hx.trans hy.symm)),hconf⟩
  have C : Code r E n s s := by simpa only [encodeTemplate_edges] using R.code hr
  have htrim : Trimmed (templateEdges (encodeTemplate E)) s s n := by
    exact ⟨fun i hi u hu => R.productive hi ((R.reachable hi u).mp hu),
      fun i hi u _ _ h => (R.reachable hi.le u).mpr ((R.step i hi).input h)⟩
  refine ⟨E,by rwa [encodeTemplate_edges] at htrim,C,fun _ _ _ _ _ hv hw =>
    hv.2.2.trans hw.2.2.symm,?_⟩
  have hcount (m : ℕ) : block E 0 m s s = I.card ^ m := by
    induction m with
    | zero => simp [block_zero]
    | succ m ih =>
      rw [block_add E 0 m 1,Matrix.mul_apply,Finset.sum_eq_single s]
      · rw [ih,block_one_count,pow_succ']
        have hcard : Fintype.card {c : A // E (0+m) s c s} = I.card := by
          simp [E]
        rw [hcard]
      · intro u _ hu
        have hz : IsEmpty {c : A // E (0+m) u c s} := ⟨fun c => hu c.property.1⟩
        rw [block_one_count,Fintype.card_eq_zero,zero_mul]
      · simp
  rw [accepted_card_eq_block C,hcount,he,Nat.cast_pow]

theorem width_four_exact (WPG : WeightedPerfectTheorem.{v}) (SPG : StrongPerfectTheorem.{v})
    (s : S) (a : A) (hr : ∀ a, r a a) (hs : ∀ a b, r a b → r b a)
    (hw : Fintype.card S ≤ 4) (n : ℕ) : (codeMax r s n : ℝ) = alphabetAlpha r ^ n := by
  apply le_antisymm
  · obtain ⟨E,_,C,he⟩ := codeMax_mem r s a n hr
    have : Nonempty (AcceptedWord E n s s) := Fintype.card_pos_iff.mp
      (by rw [← he]; exact codeMax_pos r s a n hr)
    rw [he]
    exact width_four_upper WPG SPG C hr hs (fun i _ =>
      (Fintype.card_le_of_injective (fun u : CutState E n s s i => u.val) Subtype.val_injective).trans hw)
  · obtain ⟨E,ht,C,_,he⟩ := product_code s a hr n
    rw [← he]
    exact_mod_cast le_codeMax r s a n hr ⟨E,ht,C,rfl⟩

/-- Use Boolean residuals. No unambiguity is assumed for the input. -/
theorem ambiguous_width_two (WPG : WeightedPerfectTheorem.{u}) (SPG : StrongPerfectTheorem.{u})
    {E : Edges A S} {s t : S} {n : ℕ} (hr : ∀ a, r a a) (hs : ∀ a b, r a b → r b a)
    (hI : IndependentLanguage r (acceptedLanguage E n s t))
    (hw : ∀ i < n, Fintype.card (CutState E n s t i) ≤ 2) :
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ alphabetAlpha r ^ n := by
  rw [← acceptedWord_nondet_card]
  cases isEmpty_or_nonempty (AcceptedWord (residualEdges A n) n (nondetStart E n s t) (residualFinish A n)) with
  | inl he =>
    rw [Fintype.card_eq_zero,Nat.cast_zero]
    exact pow_nonneg (alpha_nonneg _ _) _
  | inr he =>
    exact width_four_upper WPG SPG (residual_code (acceptedLanguage_length E n s t) hI)
      hr hs (fun i hi => (nondet_residual_width E n s t i).trans
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (hw i hi)))

#print axioms alphabetAlpha_le
#print axioms product_code
#print axioms width_four_exact
#print axioms ambiguous_width_two

end Width.GuardGrowth
