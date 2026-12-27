import Width.Nondeterministic
import Width.Rectangles

open Filter Set Function
open scoped Topology Classical

namespace Width

variable {A : Type*} [Fintype A]

/-- Reordering a word places its old coordinate `π i` at new position i. -/
def orderedLanguage (n : ℕ) (L : Set (List A)) (π : Equiv.Perm (Fin n)) : Set (List A) :=
  {w | ∃ v : Fin n → A, List.ofFn v ∈ L ∧ w = List.ofFn (v ∘ π)}

omit [Fintype A] in theorem orderedLanguage_length {n : ℕ} {L : Set (List A)} (π : Equiv.Perm (Fin n)) :
    ∀ w ∈ orderedLanguage n L π, w.length = n := by
  rintro _ ⟨v,_,rfl⟩
  exact List.length_ofFn

omit [Fintype A] in theorem ofFn_mem_orderedLanguage {n : ℕ} {L : Set (List A)}
    (π : Equiv.Perm (Fin n)) (v : Fin n → A) :
    List.ofFn v ∈ orderedLanguage n L π ↔ List.ofFn (v ∘ π.symm) ∈ L := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hh := List.ofFn_injective he
    simpa [hh,Function.comp_def] using ha
  · intro h
    exact ⟨v ∘ π.symm,h,by simp [Function.comp_def]⟩

theorem orderedLanguage_card {n : ℕ} {L : Set (List A)} (π : Equiv.Perm (Fin n)) :
    Fintype.card (LanguageWord n (orderedLanguage n L π)) = Fintype.card (LanguageWord n L) := by
  refine Fintype.card_congr
    { toFun := fun v => ⟨v.val ∘ π.symm,(ofFn_mem_orderedLanguage π v.val).mp v.property⟩
      invFun := fun v => ⟨v.val ∘ π,(ofFn_mem_orderedLanguage π _).mpr
        (by simpa [Function.comp_def] using v.property)⟩
      left_inv := fun v => Subtype.ext (by funext i; simp [Function.comp_def])
      right_inv := fun v => Subtype.ext (by funext i; simp [Function.comp_def]) }

omit [Fintype A] in theorem independentLanguage_ordered {n : ℕ} {L : Set (List A)} {r : A → A → Prop}
    (hI : IndependentLanguage r L) (π : Equiv.Perm (Fin n)) :
    IndependentLanguage r (orderedLanguage n L π) := by
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ h
  have h' : List.Forall₂ r (List.ofFn v) (List.ofFn w) := by
    apply forall₂_ofFn
    intro i
    have hpt := (List.forall₂_iff_get.mp h).2 (π.symm i).val
      (by simp) (by simp)
    simpa [Function.comp_def] using hpt
  exact congrArg (fun a => List.ofFn (a ∘ π)) (List.ofFn_injective (hI _ hv _ hw h'))

/-- Transfer any cut predicate whose occurrences bound the number of
    nonempty residuals by one uniform constant. -/
theorem residual_bounded_cuts_density_zero {H : Type*} [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ)
    (n : ℕ → ℕ) (L : ℕ → Set (List A))
    (hL : ∀ j w, w ∈ L j → w.length = n j)
    (hI : ∀ j, IndependentLanguage r (L j)) (small : ℕ → ℕ → Prop)
    [∀ j, DecidablePred (small j)]
    (W : ℕ) (hW : 1 ≤ W)
    (hsmall : ∀ j i, small j i →
      Fintype.card (CutState (residualEdges A (n j)) (n j) (residualStart (L j) (hL j))
        (residualFinish A (n j)) i) ≤ W)
    (hn : Tendsto n atTop atTop)
    (hRate : Tendsto (fun j => (Fintype.card (LanguageWord (n j) (L j)) : ℝ) ^
      ((n j : ℝ)⁻¹)) atTop (𝓝 τ)) :
    Tendsto (fun j => (((Finset.range (n j+1)).filter (small j)).card : ℝ) / (n j+1))
      atTop (𝓝 0) := by
  let S j := ResidualState A (n j)
  let E j := residualEdges A (n j)
  let s j := residualStart (L j) (hL j)
  let t j := residualFinish A (n j)
  have hC (j : ℕ) : Code r (E j) (n j) (s j) (t j) := residual_code (hL j) (hI j)
  have hcard (j : ℕ) : Fintype.card (AcceptedWord (E j) (n j) (s j) (t j)) =
      Fintype.card (LanguageWord (n j) (L j)) := acceptedWord_residual_card (hL j)
  have hf := narrow_cut_density_zero ts Rep hr hτ hc W hW S E n s t hC hn
    (by simpa only [hcard] using hRate)
  refine squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_ hf
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (n j+1 : ℝ))
  exact_mod_cast Finset.card_le_card (show (Finset.range (n j+1)).filter (small j) ⊆
      narrowCuts (E j) (n j) (s j) (t j) W from fun i hi => by
    have hi' := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi'.1,hsmall j i hi'.2⟩)

/-- Exact binary unfolding rank dichotomy from 3163 §5(3).  Each word
    length admits its own coordinate order and its own field. -/
theorem unfolding_rank_cut_density_zero {H : Type*} [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ)
    (n : ℕ → ℕ) (L : ℕ → Set (List A)) (hI : ∀ j, IndependentLanguage r (L j))
    (π : ∀ j, Equiv.Perm (Fin (n j))) (K : ℕ → Type*) [∀ j, Field (K j)]
    (R : ℕ) (hn : Tendsto n atTop atTop)
    (hRate : Tendsto (fun j => (Fintype.card (LanguageWord (n j) (L j)) : ℝ) ^
      ((n j : ℝ)⁻¹)) atTop (𝓝 τ)) :
    Tendsto (fun j =>
      (((Finset.range (n j+1)).filter
        (fun i => (indicatorUnfolding (K j) (orderedLanguage (n j) (L j) (π j)) (n j) i).rank ≤ R)).card : ℝ) /
        (n j+1)) atTop (𝓝 0) := by
  let L' j := orderedLanguage (n j) (L j) (π j)
  have hl (j : ℕ) : ∀ w ∈ L' j, w.length = n j := orderedLanguage_length (π j)
  have hi (j : ℕ) : IndependentLanguage r (L' j) := independentLanguage_ordered (hI j) (π j)
  refine residual_bounded_cuts_density_zero ts Rep hr hτ hc n L' hl hi
    (fun j i => (indicatorUnfolding (K j) (L' j) (n j) i).rank ≤ R) (2^R)
    (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)) ?_ hn ?_
  · intro j i h
    exact (residual_row_card_le_rank (K := K j) (L' j) (n j) i (hl j)).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h)
  · simpa only [L',orderedLanguage_card] using hRate

/-- The same density-zero consequence for Boolean rectangle rank thresholds. -/
theorem rectangle_rank_cut_density_zero {H : Type*} [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ)
    (n : ℕ → ℕ) (L : ℕ → Set (List A)) (hI : ∀ j, IndependentLanguage r (L j))
    (π : ∀ j, Equiv.Perm (Fin (n j))) (R : ℕ) (hn : Tendsto n atTop atTop)
    (hRate : Tendsto (fun j => (Fintype.card (LanguageWord (n j) (L j)) : ℝ) ^
      ((n j : ℝ)⁻¹)) atTop (𝓝 τ)) :
    Tendsto (fun j =>
      (((Finset.range (n j+1)).filter
        (fun i => HasRectangleCover (orderedLanguage (n j) (L j) (π j)) (n j) i R)).card : ℝ) /
        (n j+1)) atTop (𝓝 0) := by
  let L' j := orderedLanguage (n j) (L j) (π j)
  have hl (j : ℕ) : ∀ w ∈ L' j, w.length = n j := orderedLanguage_length (π j)
  have hi (j : ℕ) : IndependentLanguage r (L' j) := independentLanguage_ordered (hI j) (π j)
  refine residual_bounded_cuts_density_zero ts Rep hr hτ hc n L' hl hi
    (fun j i => HasRectangleCover (L' j) (n j) i R) (2^R)
    (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)) ?_ hn ?_
  · exact fun j i h => residual_row_card_le_rectangle (L' j) (n j) i R (hl j) h
  · simpa only [L',orderedLanguage_card] using hRate

#print axioms orderedLanguage_card
#print axioms unfolding_rank_cut_density_zero
#print axioms rectangle_rank_cut_density_zero

end Width

