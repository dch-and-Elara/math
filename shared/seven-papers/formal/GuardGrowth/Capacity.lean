import GuardGrowth.Rename
import GuardGrowth.Rates

namespace Width.GuardGrowth

open Set
open scoped Classical

variable {A S H : Type*} [Fintype A] [Fintype S] [Fintype H] {r : A → A → Prop}
  {τ : ℝ} {E : Edges A S} {n : ℕ} {s t : S}

theorem accepted_le_theta (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ)
    (hr : ∀ a, r a a) (C : Code r E n s t) :
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ τ^n := by
  rw [accepted_card_eq_block C]
  exact block_le_theta Rep hτ C hr ⟨[],rfl,rfl⟩ ⟨[],by simp,rfl⟩

theorem bounded_width_rate_le_theta (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ)
    (hr : ∀ a, r a a) (s : S) (a : A) : upperRate (codeMax r s) ≤ τ := by
  apply csSup_le (s := nthRoot (codeMax r s) '' Ici (1 : ℕ))
    ⟨_,mem_image_of_mem _ (show (1 : ℕ) ∈ Ici 1 by simp)⟩
  rintro _ ⟨m,hm,rfl⟩
  obtain ⟨F,_,C,he⟩ := codeMax_mem r s a m hr
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) (accepted_le_theta Rep hτ hr C)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [Real.pow_rpow_inv_natCast hτ.le (Nat.ne_of_gt (show 0 < m from hm))] at hh
  rw [nthRoot,he]
  exact hh

omit [Fintype A] [Fintype S] in
theorem independent_of_code (C : Code r E n s t) :
    IndependentLanguage r (acceptedLanguage E n s t) := by
  rintro v ⟨hv,hV⟩ w ⟨hw,hW⟩ hc
  obtain ⟨p,rfl,hP⟩ := (reads_iff_walk v).mp hV
  obtain ⟨q,rfl,hQ⟩ := (reads_iff_walk w).mp hW
  exact C.independent ((word_length p).symm.trans hv) ((word_length q).symm.trans hw) hP hQ hc

theorem language_card (E : Edges A S) (n : ℕ) (s t : S) :
    Fintype.card (LanguageWord n (acceptedLanguage E n s t)) =
      Fintype.card (AcceptedWord E n s t) := by
  rw [← acceptedWord_nondet_card,nondetStart,acceptedWord_residual_card]

/-- The set defining ordinary Shannon capacity, over all nonempty
independent languages of a single positive block length. -/
def ordinaryRates (r : A → A → Prop) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ ∃ L : Set (List A), (∀ w ∈ L, w.length = n) ∧
    IndependentLanguage r L ∧ Nonempty (LanguageWord n L) ∧
    x = (Fintype.card (LanguageWord n L) : ℝ) ^ (n : ℝ)⁻¹}

noncomputable def widthRate (r : A → A → Prop) (k : ℕ) :=
  upperRate (codeMax r (0 : Fin (k+1)))

theorem width_block_mem (a : A) (hr : ∀ a, r a a) (s : S) (hn : 0 < n) :
    nthRoot (codeMax r s) n ∈ ordinaryRates r := by
  obtain ⟨F,_,C,he⟩ := codeMax_mem r s a n hr
  refine ⟨n,hn,acceptedLanguage F n s s,acceptedLanguage_length _ _ _ _,
    independent_of_code C,Fintype.card_pos_iff.mp ?_,?_⟩
  · rw [language_card,← he]
    exact codeMax_pos r s a n hr
  · rw [language_card,← he]; rfl

theorem ordinary_rate_le_width (a : A) (hr : ∀ a, r a a) {x : ℝ} (hx : x ∈ ordinaryRates r) :
    ∃ k, x ≤ widthRate r k := by
  obtain ⟨m,hm,L,hL,hI,hn,rfl⟩ := hx
  let k := Fintype.card (ResidualState A m)
  let z := (0 : Fin (k+1))
  have C := residual_code hL hI
  rw [← acceptedWord_residual_card hL]
  have : Nonempty (AcceptedWord (residualEdges A m) m (residualStart L hL) (residualFinish A m)) :=
    Fintype.card_pos_iff.mp (by rw [acceptedWord_residual_card hL]; exact Fintype.card_pos_iff.mpr hn)
  have hmem := codeScore_of_width z C hr (fun i _ => by
    rw [Fintype.card_fin]
    exact (Fintype.card_le_of_injective (fun u : CutState (residualEdges A m) m
      (residualStart L hL) (residualFinish A m) i => u.val) Subtype.val_injective).trans
      (Nat.le_succ k))
  refine ⟨k,?_⟩
  have hle := le_codeMax r z a m hr hmem
  apply le_trans (b := nthRoot (codeMax r z) m)
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact root_le_upperRate _ _ (codeMax_zero r z a hr) (fun i j => codeMax_supermul r z a i j hr)
      (productMax_submul r z a) (fun i => codeMax_le_productMax r z a i hr) hm

/-- Equality of the two capacity suprema. The width index starts at one. -/
theorem sup_width_eq_capacity (a : A) (hr : ∀ a, r a a) :
    sSup (range (widthRate r)) = sSup (ordinaryRates r) := by
  have hw (k : ℕ) : widthRate r k ≤ (Fintype.card A : ℝ) := by
    apply csSup_le (s := nthRoot (codeMax r (0 : Fin (k+1))) '' Ici (1 : ℕ))
      ⟨_,mem_image_of_mem _ (show (1 : ℕ) ∈ Ici 1 by simp)⟩
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨F,_,_,he⟩ := codeMax_mem r (0 : Fin (k+1)) a m hr
    have hle := Fintype.card_le_of_injective
      (fun w : AcceptedWord F m 0 0 => w.val) Subtype.val_injective
    rw [Fintype.card_fun,Fintype.card_fin,← he] at hle
    apply le_trans (b := ((Fintype.card A : ℝ)^m) ^ (m : ℝ)⁻¹)
    · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    · exact (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _)
        (Nat.ne_of_gt (show 0 < m from hm))).le
  have hbw : BddAbove (range (widthRate r)) := ⟨_,by rintro _ ⟨k,rfl⟩; exact hw k⟩
  have hbo : BddAbove (ordinaryRates r) := by
    refine ⟨(Fintype.card A : ℝ),fun x hx => ?_⟩
    obtain ⟨k,hk⟩ := ordinary_rate_le_width a hr hx
    exact hk.trans (hw k)
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨k,rfl⟩
    apply csSup_le (s := nthRoot (codeMax r (0 : Fin (k+1))) '' Ici (1 : ℕ))
      ⟨_,mem_image_of_mem _ (show (1 : ℕ) ∈ Ici 1 by simp)⟩
    rintro _ ⟨m,hm,rfl⟩
    exact le_csSup hbo (width_block_mem a hr _ hm)
  · apply csSup_le ⟨_,width_block_mem a hr () (n := 1) (by decide)⟩
    intro x hx
    obtain ⟨k,hk⟩ := ordinary_rate_le_width a hr hx
    exact hk.trans (le_csSup hbw (mem_range_self k))

#print axioms bounded_width_rate_le_theta
#print axioms sup_width_eq_capacity

end Width.GuardGrowth
