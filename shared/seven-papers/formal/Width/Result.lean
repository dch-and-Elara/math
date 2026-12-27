import Width.GraphRun
import Width.LiftSemi
import Rate.Compressed
import Rate.Limit
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.Basic

open scoped BigOperators

namespace Width

universe uS

/-- The actual countable set of narrow cuts, among the n+1 layer boundaries. -/
noncomputable def narrowCuts {A S : Type*} [Fintype S] (E : Edges A S)
    (n : ℕ) (s t : S) (W : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter (fun j => Fintype.card (CutState E n s t j) ≤ W)

theorem order_marked_cuts (cuts : Finset ℕ) (n : ℕ) (h₀ : 0 ∈ cuts)
    (hn : n ∈ cuts) (hcut : ∀ i ∈ cuts, i ≤ n) :
    ∃ (k : ℕ) (c : ℕ → ℕ), cuts.card = k+1 ∧ c 0 = 0 ∧ c k = n ∧
      (∀ j ≤ k, c j ∈ cuts) ∧ ∀ j < k, c j < c (j+1) := by
  classical
  have hpos := Finset.card_pos.mpr (show cuts.Nonempty from ⟨0,h₀⟩)
  let k := cuts.card - 1
  have hk : cuts.card = k+1 := by dsimp [k]; omega
  let c : ℕ → ℕ := fun j =>
    if hj : j < cuts.card then cuts.orderEmbOfFin rfl ⟨j,hj⟩ else n
  refine ⟨k,c,hk,?_,?_,?_,?_⟩
  · simp only [c, dite_eq_left hpos, Finset.orderEmbOfFin_zero rfl hpos]
    exact Nat.eq_zero_of_le_zero (Finset.min'_le cuts 0 h₀)
  · have h : k < cuts.card := by omega
    simp only [c, dite_eq_left h, k, Finset.orderEmbOfFin_last rfl hpos]
    exact le_antisymm (hcut _ (Finset.max'_mem _ _)) (Finset.le_max' cuts _ hn)
  · intro j hj
    have hh : j < cuts.card := by omega
    simp [c,hh,Finset.orderEmbOfFin_mem]
  · intro j hj
    have h₁ : j < cuts.card := by omega
    have h₂ : j+1 < cuts.card := by omega
    simpa only [c,dite_eq_left h₁,dite_eq_left h₂] using
      (cuts.orderEmbOfFin rfl).strictMono (show (⟨j,h₁⟩ : Fin cuts.card) < ⟨j+1,h₂⟩ from Nat.lt_succ_self j)

/-- Main graph inequality for a positive density of cuts of width at most W.
    Constants are uniform over every finite type of state names. -/
theorem fixed_width_density_gap {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ δ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (hδ : 0 < δ)
    (W : ℕ) (hW : 1 ≤ W) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (S : Type uS) [Fintype S] (E : Edges A S) (n : ℕ) (s t : S), Code r E n s t →
      δ * (n+1 : ℝ) ≤ ((narrowCuts E n s t W).card : ℝ) →
      (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ C * R^n := by
  classical
  obtain ⟨tests,htests⟩ :=
    liftedGauge_unit_semialgebraic ts (K := SmallGuard W) SmallGuard.rel SmallGuard.ne_of_rel
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ := Rate.compressed_gap (Fintype.card A) hτ hc hδ
    (smallGauge W) tests (fun x hx y h => (htests y x h).mpr hx)
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro S _ E n s t hcode hd
  by_cases hu : Nonempty (AcceptedWord E n s t)
  · let : Nonempty (AcceptedWord E n s t) := hu
    let : Subsingleton (CutState E n s t n) := finish_subsingleton
    let : Unique (CutState E n s t 0) :=
      { default := Classical.choice start_active_of_nonempty
        uniq := fun _ => Subsingleton.elim _ _ }
    let : Unique (CutState E n s t n) :=
      { default := Classical.choice finish_active_of_nonempty
        uniq := fun _ => Subsingleton.elim _ _ }
    let cuts := narrowCuts E n s t W
    have h₀ : 0 ∈ cuts := by simp [cuts,narrowCuts,hW]
    have hn : n ∈ cuts := by simp [cuts,narrowCuts,hW]
    have hall : ∀ i ∈ cuts, i ≤ n := by
      intro i hi
      exact Nat.le_of_lt_succ ((Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp)
    obtain ⟨k,c,hk,hc₀,hcn,hc,hmono⟩ := order_marked_cuts cuts n h₀ hn hall
    have hcut : ∀ j ≤ k, c j ≤ n := fun j hj => hall _ (hc j hj)
    have hnarrow : ∀ j ≤ k, Fintype.card (CutState E n s t (c j)) ≤ W :=
      fun j hj => (Finset.mem_filter.mp (hc j hj)).2
    have hd' : δ*(n+1 : ℝ) ≤ (k : ℝ)+1 := by
      change δ*(n+1 : ℝ) ≤ (cuts.card : ℝ) at hd
      simpa [hk] using hd
    exact hgap (graphRun hcode hr Rep hτ W k c hc₀ hcn hmono hcut hnarrow hd')
  · let : IsEmpty (AcceptedWord E n s t) := not_nonempty_iff.mp hu
    simpa using (mul_nonneg hC.le (pow_nonneg hR.le n))

/-- Lovász theta in the confusability convention. -/
noncomputable def graphTheta {A : Type*} [Fintype A] (G : SimpleGraph A) : ℝ :=
  weightedTheta G.Adj 1

/-- Graph specialization. The alphabet certificate is the optimal
    complementary orthonormal representation at the Lovász number. -/
theorem lovasz_narrow_cut_gap {A H : Type*} [Fintype A] [Fintype H] [Nonempty A]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) (G : SimpleGraph A)
    (Rep : AlphabetRepresentation (H := H) (fun a b => a = b ∨ G.Adj a b) (graphTheta G))
    (hc : ConjugateAbove (graphTheta G)) {δ : ℝ} (hδ : 0 < δ) (W : ℕ) (hW : 1 ≤ W) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < graphTheta G ∧
      ∀ (S : Type uS) [Fintype S] (E : Edges A S) (n : ℕ) (s t : S),
      Code (fun a b => a = b ∨ G.Adj a b) E n s t →
      δ * (n+1 : ℝ) ≤ ((narrowCuts E n s t W).card : ℝ) →
      (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ C * R^n := by
  have hτ : 0 < graphTheta G := by
    have hh := ThetaGauge.abs_apply_le_W G.Adj (fun i j h => G.ne_of_adj h) (1 : A → ℝ)
      (Classical.choice ‹Nonempty A›)
    rw [ThetaGauge.W_of_nonneg G.Adj (by simp)] at hh
    exact zero_lt_one.trans_le (by simpa [graphTheta] using hh)
  exact fixed_width_density_gap ts Rep (fun a => Or.inl rfl) hτ hc hδ W hW




open Filter
open scoped Topology

/-- Density-zero consequence for a sequence whose rate approaches the
    certified Lovász value. The state type may vary with the index. -/
theorem narrow_cut_density_zero {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (W : ℕ) (hW : 1 ≤ W)
    (S : ℕ → Type uS) [∀ j, Fintype (S j)] (E : ∀ j, Edges A (S j))
    (n : ℕ → ℕ) (s t : ∀ j, S j) (C : ∀ j, Code r (E j) (n j) (s j) (t j))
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
  obtain ⟨C₀,R,hC₀,hR,hRτ,hgap⟩ := fixed_width_density_gap ts Rep hr hτ hc hδ W hW
  exact ⟨C₀,R,hC₀,hR,hRτ,fun j hj =>
    hgap (S j) (E j) (n j) (s j) (t j) (C j) ((le_div_iff₀ (by positivity)).mp hj)⟩

end Width

