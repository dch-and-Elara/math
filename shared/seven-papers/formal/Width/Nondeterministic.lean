import Width.Residual

open Set Filter
open scoped Topology

namespace Width

variable {A S : Type*} [Fintype A] [Fintype S]

/-- The accepted language of an arbitrary layered automaton with Boolean semantics. -/
def acceptedLanguage (E : Edges A S) (n : ℕ) (s t : S) : Set (List A) :=
  {w | w.length = n ∧ Reads E 0 s w t}

theorem acceptedLanguage_length (E : Edges A S) (n : ℕ) (s t : S) :
    ∀ w ∈ acceptedLanguage E n s t, w.length = n :=
  fun _ h => h.1

def nondetStart (E : Edges A S) (n : ℕ) (s t : S) : ResidualState A n :=
  residualStart (acceptedLanguage E n s t) (acceptedLanguage_length E n s t)

def LanguageWord (n : ℕ) (L : Set (List A)) := {w : Fin n → A // List.ofFn w ∈ L}

noncomputable instance (n : ℕ) (L : Set (List A)) : Fintype (LanguageWord n L) := by
  classical
  unfold LanguageWord
  infer_instance

theorem acceptedWord_residual_card {L : Set (List A)} {n : ℕ}
    (hL : ∀ w ∈ L, w.length = n) :
    Fintype.card (AcceptedWord (residualEdges A n) n (residualStart L hL) (residualFinish A n)) =
      Fintype.card (LanguageWord n L) := by
  classical
  have h (w : Fin n → A) :
      (∃ p : Segment (residualEdges A n) 0 n (residualStart L hL) (residualFinish A n),
        ∀ j, (p.val j).1 = w j) ↔ List.ofFn w ∈ L :=
    (reads_ofFn_iff_segment w).symm.trans (residual_accepts hL (List.length_ofFn))
  exact Fintype.card_congr (Equiv.subtypeEquivRight h)

theorem acceptedWord_nondet_card (E : Edges A S) (n : ℕ) (s t : S) :
    Fintype.card (AcceptedWord (residualEdges A n) n (nondetStart E n s t) (residualFinish A n)) =
      Fintype.card (AcceptedWord E n s t) := by
  classical
  rw [nondetStart,acceptedWord_residual_card]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro w
  change ((List.ofFn w).length = n ∧ Reads E 0 s (List.ofFn w) t) ↔ _
  simpa only [List.length_ofFn,true_and] using reads_ofFn_iff_segment w

/-- The residual of a prefix is the union of suffix languages of active
    original states reached by that prefix. -/
theorem residual_of_nondet_prefix (E : Edges A S) (n : ℕ) (s t : S) (v w : List A) :
    v ++ w ∈ acceptedLanguage E n s t ↔
      ∃ u : CutState E n s t v.length, Reads E 0 s v u.val ∧
        v.length + w.length = n ∧ Reads E v.length u.val w t := by
  constructor
  · rintro ⟨hlen,h⟩
    rw [List.length_append] at hlen
    obtain ⟨u,hv,hw⟩ := (reads_append v w 0 s t).mp h
    rw [Nat.zero_add] at hw
    exact ⟨⟨u,reads_reachable hv,reads_productive hw hlen⟩,hv,hlen,hw⟩
  · rintro ⟨u,hv,hlen,hw⟩
    exact ⟨by simpa only [List.length_append] using hlen,
      (reads_append v w 0 s t).mpr ⟨u.val,hv,by simpa only [Nat.zero_add] using hw⟩⟩

/-- The usual subset bound, proved using only states on successful paths. -/
theorem nondet_residual_width (E : Edges A S) (n : ℕ) (s t : S) (i : ℕ) :
    Fintype.card (CutState (residualEdges A n) n (nondetStart E n s t) (residualFinish A n) i) ≤
      2 ^ Fintype.card (CutState E n s t i) := by
  apply residual_width_le_of_union (acceptedLanguage_length E n s t)
    (fun v (u : CutState E n s t i) => Reads E 0 s v u.val)
    (fun u w => i+w.length=n ∧ Reads E i u.val w t)
  intro v h w
  subst i
  exact residual_of_nondet_prefix E n s t v w

theorem nondet_narrowCuts_subset (E : Edges A S) (n : ℕ) (s t : S) (W : ℕ) :
    narrowCuts E n s t W ⊆
      narrowCuts (residualEdges A n) n (nondetStart E n s t) (residualFinish A n) (2^W) := by
  classical
  intro i hi
  have h := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h.1,(nondet_residual_width E n s t i).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h.2)⟩

/-- The strict gap holds even when the original presentation is ambiguous. -/
theorem nondet_width_density_gap {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ δ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (hδ : 0 < δ) (W : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (S : Type*) [Fintype S] (E : Edges A S) (n : ℕ) (s t : S),
      IndependentLanguage r (acceptedLanguage E n s t) →
      δ * (n+1 : ℝ) ≤ ((narrowCuts E n s t W).card : ℝ) →
      (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ C * R^n := by
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ :=
    fixed_width_density_gap ts Rep hr hτ hc hδ (2^W) (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _))
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro S _ E n s t hI hd
  have hcode := residual_code (acceptedLanguage_length E n s t) hI
  have hcard := Finset.card_le_card (nondet_narrowCuts_subset E n s t W)
  -- The output cardinality is the same language count.
  rw [← acceptedWord_nondet_card E n s t]
  exact hgap _ _ n _ _ hcode (hd.trans (by exact_mod_cast hcard))

theorem nondet_narrow_cut_density_zero {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (W : ℕ)
    (S : ℕ → Type*) [∀ j, Fintype (S j)] (E : ∀ j, Edges A (S j))
    (n : ℕ → ℕ) (s t : ∀ j, S j)
    (hI : ∀ j, IndependentLanguage r (acceptedLanguage (E j) (n j) (s j) (t j)))
    (hn : Tendsto n atTop atTop)
    (hRate : Tendsto (fun j => (Fintype.card (AcceptedWord (E j) (n j) (s j) (t j)) : ℝ)
      ^ ((n j : ℝ)⁻¹)) atTop (𝓝 τ)) :
    Tendsto (fun j => ((narrowCuts (E j) (n j) (s j) (t j) W).card : ℝ) / (n j+1))
      atTop (𝓝 0) := by
  apply Rate.vanish n (fun j => (Fintype.card (AcceptedWord (E j) (n j) (s j) (t j)) : ℝ))
    (fun j => ((narrowCuts (E j) (n j) (s j) (t j) W).card : ℝ) / (n j+1))
    hn (fun _ => Nat.cast_nonneg _) (fun _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
    _ hRate
  intro δ hδ
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ := nondet_width_density_gap ts Rep hr hτ hc hδ W
  exact ⟨C,R,hC,hR,hRτ,fun j hj =>
    hgap (S j) (E j) (n j) (s j) (t j) (hI j) ((le_div_iff₀ (by positivity)).mp hj)⟩

#print axioms nondet_residual_width
#print axioms nondet_width_density_gap
#print axioms nondet_narrow_cut_density_zero

end Width



