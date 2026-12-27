import Width.RankRows

open Set Function

namespace Width

variable {A : Type*} [Fintype A]

/-- Boolean rectangle cover of the ones of the cut indicator. -/
def HasRectangleCover (L : Set (List A)) (n i k : ℕ) : Prop :=
  ∃ (left : Fin k → Set (Fin i → A)) (right : Fin k → Set (Fin (n-i) → A)),
    ∀ a b, (List.ofFn a ++ List.ofFn b ∈ L ↔ ∃ j, a ∈ left j ∧ b ∈ right j)

/-- Membership of the prefix in the left sides of the rectangles determines
    the complete residual language, even when the rectangles overlap. -/
theorem residual_row_card_le_rectangle (L : Set (List A)) (n i k : ℕ)
    (hL : ∀ w ∈ L, w.length = n) (hcover : HasRectangleCover L n i k) :
    Fintype.card (CutState (residualEdges A n) n (residualStart L hL) (residualFinish A n) i) ≤
      2^k := by
  classical
  let R := CutState (residualEdges A n) n (residualStart L hL) (residualFinish A n) i
  obtain ⟨left,right,hcover⟩ := hcover
  have hrep (p : R) : ∃ v : Fin i → A, ∀ w, w ∈ p.val.val ↔ List.ofFn v ++ w ∈ L := by
    obtain ⟨a,ha,hr⟩ := residual_active_prefix (hL := hL) p
    obtain ⟨v,hv⟩ := exists_ofFn_of_length a ha
    exact ⟨v,by simpa only [hv] using hr⟩
  choose repr hre using hrep
  let enc : R → Set (Fin k) := fun p => {j | repr p ∈ left j}
  have hinj : Injective enc := by
    intro p q he
    apply Subtype.ext
    apply Subtype.ext
    ext w
    have htransfer (x y : R) (hxy : enc x = enc y) (hw : w ∈ x.val.val) : w ∈ y.val.val := by
      have hl := hL _ ((hre x w).mp hw)
      rw [List.length_append, List.length_ofFn] at hl
      obtain ⟨z,hz⟩ := exists_ofFn_of_length w (show w.length = n-i by omega)
      rw [hre y,← hz,hcover]
      obtain ⟨j,hj,hR⟩ := (hcover (repr x) z).mp (hz ▸ (hre x w).mp hw)
      have hxj : j ∈ enc x := hj
      rw [hxy] at hxj
      exact ⟨j,hxj,hR⟩
    exact ⟨htransfer p q he,htransfer q p he.symm⟩
  simpa [Fintype.card_set] using Fintype.card_le_of_injective enc hinj

/-- Monotonicity in the permitted number of rectangles. -/
theorem HasRectangleCover.mono {L : Set (List A)} {n i k m : ℕ}
    (h : HasRectangleCover L n i k) (hm : k ≤ m) : HasRectangleCover L n i m := by
  classical
  obtain ⟨l,r,h⟩ := h
  let left : Fin m → Set (Fin i → A) :=
    fun j => if hj : j.val < k then l ⟨j.val,hj⟩ else ∅
  let right : Fin m → Set (Fin (n-i) → A) :=
    fun j => if hj : j.val < k then r ⟨j.val,hj⟩ else ∅
  refine ⟨left,right,fun a b => (h a b).trans ?_⟩
  constructor
  · rintro ⟨j,hj,hj'⟩
    exact ⟨⟨j.val,j.isLt.trans_le hm⟩, by simpa [left,j.isLt] using hj,
      by simpa [right,j.isLt] using hj'⟩
  · rintro ⟨j,hj,hj'⟩
    by_cases hlt : j.val < k
    · exact ⟨⟨j.val,hlt⟩,by simpa [left,hlt] using hj,by simpa [right,hlt] using hj'⟩
    · simp [left,hlt] at hj

#print axioms residual_row_card_le_rectangle

end Width
