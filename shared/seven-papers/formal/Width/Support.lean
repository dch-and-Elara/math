import Width.Nondeterministic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Filter
open scoped BigOperators Classical Topology

namespace Width

variable {A S : Type*} [Fintype S]

/-- Support edges of an ordinary nonnegative weighted automaton. -/
def supportEdges (T : ℕ → S → A → S → ℝ) : Edges A S :=
  fun i s a t => 0 < T i s a t

/-- Sum of path weights for a prescribed word in the usual sum-product
    semantics. The empty word has weight one at matching endpoints. -/
noncomputable def wordWeight (T : ℕ → S → A → S → ℝ) :
    ℕ → S → List A → S → ℝ
  | _, s, [], t => if s = t then 1 else 0
  | i, s, a :: w, t => ∑ u, T i s a u * wordWeight T (i+1) u w t

theorem wordWeight_nonnegative (T : ℕ → S → A → S → ℝ)
    (hT : ∀ i s a t, 0 ≤ T i s a t) (i : ℕ) (s t : S) (w : List A) :
    0 ≤ wordWeight T i s w t := by
  classical
  induction w generalizing i s with
  | nil => by_cases h : s = t <;> simp [wordWeight,h]
  | cons a w ih =>
    exact Finset.sum_nonneg fun u _ => mul_nonneg (hT i s a u) (ih (i+1) u)

theorem wordWeight_pos_iff (T : ℕ → S → A → S → ℝ)
    (hT : ∀ i s a t, 0 ≤ T i s a t) (i : ℕ) (s t : S) (w : List A) :
    0 < wordWeight T i s w t ↔ Reads (supportEdges T) i s w t := by
  classical
  induction w generalizing i s with
  | nil => by_cases h : s = t <;> simp [wordWeight,Reads,h]
  | cons a w ih =>
    change (0 < ∑ u, T i s a u * wordWeight T (i+1) u w t) ↔
      ∃ u, 0 < T i s a u ∧ Reads (supportEdges T) (i+1) u w t
    rw [Finset.sum_pos_iff_of_nonneg (fun u _ =>
      mul_nonneg (hT i s a u) (wordWeight_nonnegative T hT _ _ _ _))]
    simp only [Finset.mem_univ,true_and,← ih]
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u,pos_of_mul_pos_left hu (wordWeight_nonnegative T hT _ _ _ _),
        pos_of_mul_pos_right hu (hT i s a u)⟩
    · rintro ⟨u,ha,hw⟩
      exact ⟨u,mul_pos ha hw⟩

def positiveWeightLanguage (T : ℕ → S → A → S → ℝ) (n : ℕ) (s t : S) : Set (List A) :=
  {w | w.length = n ∧ 0 < wordWeight T 0 s w t}

theorem positiveWeightLanguage_eq (T : ℕ → S → A → S → ℝ)
    (hT : ∀ i s a t, 0 ≤ T i s a t) (n : ℕ) (s t : S) :
    positiveWeightLanguage T n s t = acceptedLanguage (supportEdges T) n s t := by
  ext w
  exact and_congr_right fun _ => wordWeight_pos_iff T hT _ _ _ _

theorem acceptedWord_language_card [Fintype A] (E : Edges A S) (n : ℕ) (s t : S) :
    Fintype.card (AcceptedWord E n s t) = Fintype.card (LanguageWord n (acceptedLanguage E n s t)) :=
  (acceptedWord_nondet_card E n s t).symm.trans
    (acceptedWord_residual_card (acceptedLanguage_length E n s t))

/-- The density gap applies directly to words with positive total weight. -/
theorem positive_weight_density_gap {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ δ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (hδ : 0 < δ) (W : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (S : Type*) [Fintype S] (T : ℕ → S → A → S → ℝ) (n : ℕ) (s t : S),
      (∀ i u a v, 0 ≤ T i u a v) →
      IndependentLanguage r (positiveWeightLanguage T n s t) →
      δ * (n+1 : ℝ) ≤ ((narrowCuts (supportEdges T) n s t W).card : ℝ) →
      (Fintype.card (LanguageWord n (positiveWeightLanguage T n s t)) : ℝ) ≤ C * R^n := by
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ := nondet_width_density_gap ts Rep hr hτ hc hδ W
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro S _ T n s t hT hI hd
  rw [positiveWeightLanguage_eq T hT] at hI ⊢
  rw [← acceptedWord_language_card]
  exact hgap S (supportEdges T) n s t hI hd

#print axioms positiveWeightLanguage_eq
#print axioms positive_weight_density_gap




/-- Density zero for the active cuts in the positive support of a
    nonnegative weighted automaton. -/
theorem positive_weight_narrow_cut_density_zero {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (W : ℕ)
    (S : ℕ → Type*) [∀ j, Fintype (S j)]
    (T : ∀ j, ℕ → S j → A → S j → ℝ) (n : ℕ → ℕ) (s t : ∀ j, S j)
    (hT : ∀ j i u a v, 0 ≤ T j i u a v)
    (hI : ∀ j, IndependentLanguage r (positiveWeightLanguage (T j) (n j) (s j) (t j)))
    (hn : Tendsto n atTop atTop)
    (hRate : Tendsto
      (fun j => (Fintype.card (LanguageWord (n j) (positiveWeightLanguage (T j) (n j) (s j) (t j))) : ℝ)
        ^ ((n j : ℝ)⁻¹)) atTop (𝓝 τ)) :
    Tendsto
      (fun j => ((narrowCuts (supportEdges (T j)) (n j) (s j) (t j) W).card : ℝ) / (n j+1))
      atTop (𝓝 0) := by
  have hlang j := positiveWeightLanguage_eq (T j) (hT j) (n j) (s j) (t j)
  exact nondet_narrow_cut_density_zero ts Rep hr hτ hc W S (fun j => supportEdges (T j)) n s t
    (fun j => hlang j ▸ hI j) hn
    (by simpa only [hlang,← acceptedWord_language_card] using hRate)

#print axioms positive_weight_narrow_cut_density_zero

end Width
