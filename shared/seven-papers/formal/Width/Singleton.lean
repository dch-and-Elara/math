import Width.BlockTheta
import Width.Density
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators

namespace Width

universe uS

variable {A S : Type*} [Fintype A] [Fintype S]

theorem gap_lengths_sum (c : ℕ → ℕ) (k : ℕ)
    (hc : ∀ j < k, c j ≤ c (j+1)) :
    ∑ j ∈ Finset.range k, (c (j+1) - c j) = c k - c 0 := by
  have hbase : ∀ j ≤ k, c 0 ≤ c j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (hc j (by omega))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hc j (by omega)) (fun j hj => hbase j (by omega))]
    have h₁ := hbase k (by omega)
    have h₂ := hc k (by omega)
    omega

theorem singleton_cut_product {E : Edges A S} {s t : S} {n k : ℕ}
    (c : ℕ → ℕ) (u : ℕ → S) (hc : ∀ j < k, c j ≤ c (j+1))
    (h₀ : c 0 = 0) (hn : c k = n)
    (ha : ∀ j ≤ k, Active E n s t (c j) (u j))
    (hu : ∀ j ≤ k, ∀ v, Active E n s t (c j) v → v = u j) :
    block E 0 n t s =
      ∏ j ∈ Finset.range k, block E (c j) (c (j+1)-c j) (u (j+1)) (u j) := by
  classical
  have hstart : u 0 = s := by
    obtain ⟨p,hp,hw⟩ := (ha 0 (Nat.zero_le _)).1
    rw [h₀, List.length_eq_zero_iff] at hp
    subst p
    exact hw.symm
  have hend : u k = t := by
    obtain ⟨p,hp,hw⟩ := (ha k le_rfl).2
    have hlen : p.length = 0 := by omega
    rw [List.length_eq_zero_iff] at hlen
    subst p
    exact hw
  have hprod : ∀ l ≤ k, block E 0 (c l) (u l) s =
      ∏ j ∈ Finset.range l, block E (c j) (c (j+1)-c j) (u (j+1)) (u j) := by
    intro l hl
    induction l with
    | zero => simp [h₀, hstart, block_zero]
    | succ l ih =>
      have hgap : c l + (c (l+1)-c l) = c (l+1) := Nat.add_sub_of_le (hc l (by omega))
      have hproductive : Productive E n t (c l + (c (l+1)-c l)) (u (l+1)) := by
        rw [hgap]
        exact (ha (l+1) hl).2
      rw [Finset.prod_range_succ, ← ih (by omega), mul_comm]
      simpa only [hgap] using block_mul_at_singleton (hu l (by omega)) hproductive
  simpa only [hn, hend] using hprod k le_rfl

/-- Uniform loss for integral scalar blocks of bounded positive length. -/
theorem short_integral_gap {τ : ℝ} (hτ : 0 < τ) (h : ConjugateAbove τ) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ m ≤ L, 0 < m → ∀ N : ℕ,
      (N : ℝ) ≤ τ^m → (N : ℝ) ≤ κ * τ^m := by
  let f : ℕ → ℝ := fun j => (⌊τ^(j+1)⌋₊ : ℝ) / τ^(j+1)
  let d : Finset ℕ := Finset.range (L+1)
  have hd : d.Nonempty := ⟨0, by simp [d]⟩
  have hf : ∀ j, f j < 1 := by
    intro j
    apply (div_lt_iff₀ (pow_pos hτ _)).mpr
    rw [one_mul]
    exact (Nat.floor_le (pow_nonneg hτ.le _)).lt_of_ne
      (conjugateAbove_pow_ne_nat hτ h (Nat.succ_pos _) _)
  let b := d.sup' hd f
  have hb : b < 1 := by
    dsimp [b]
    rw [Finset.sup'_lt_iff]
    exact fun j _ => hf j
  refine ⟨(max b 0 + 1)/2, by linarith [le_max_right b 0],
    by linarith [max_lt hb (by norm_num : (0 : ℝ) < 1)], ?_⟩
  intro m hm hm₀ N hN
  have hj : m-1 ∈ d := by simp [d]; omega
  have hm' : m-1+1 = m := by omega
  have hb' : f (m-1) ≤ b := Finset.le_sup' f hj
  have hb'' : f (m-1) ≤ (max b 0 + 1)/2 := by
    have hmax := max_lt hb (by norm_num : (0 : ℝ) < 1)
    linarith [hb'.trans (le_max_left b 0)]
  have hf' := (div_le_iff₀ (pow_pos hτ (m-1+1))).mp hb''
  rw [hm'] at hf'
  exact (Nat.cast_le.mpr (Nat.le_floor hN)).trans hf'

/-- Width-one cuts at positive density force a uniform strict exponential gap.
    The selected cuts can be separated by layers of any width. -/
theorem singleton_density_gap_marked {H : Type*} [Fintype H] {r : A → A → Prop}
    {τ δ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hr : ∀ a, r a a) (hτ : 0 < τ) (hconj : ConjugateAbove τ) (hδ : 0 < δ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (S : Type uS) [Fintype S] (E : Edges A S) (n k : ℕ) (s t : S), Code r E n s t →
      ∀ (c : ℕ → ℕ) (u : ℕ → S),
      c 0 = 0 → c k = n → (∀ j < k, c j < c (j+1)) →
      δ * (n+1 : ℝ) ≤ (k : ℝ)+1 →
      (∀ j ≤ k, Active E n s t (c j) (u j)) →
      (∀ j ≤ k, ∀ v, Active E n s t (c j) v → v = u j) →
      (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ C * R^n := by
  obtain ⟨L, hL⟩ := exists_nat_gt (2/δ)
  have hcutoff : 1 ≤ (δ/2) * (L+1 : ℕ) := by
    have hh := (div_lt_iff₀ hδ).mp hL
    push_cast
    nlinarith
  obtain ⟨κ,hκ,hκ₁,hshort⟩ := short_integral_gap hτ hconj L
  refine ⟨κ⁻¹, τ * κ^(δ/2), inv_pos.mpr hκ, mul_pos hτ (Real.rpow_pos_of_pos hκ _), ?_, ?_⟩
  · have hh := Real.rpow_lt_one hκ.le hκ₁ (show 0 < δ/2 by linarith)
    nlinarith
  intro S _ E n k s t C c u h₀ hn hmono hd ha hu
  rw [accepted_card_eq_block C, singleton_cut_product c u (fun j hj => (hmono j hj).le) h₀ hn ha hu]
  push_cast
  let len : ℕ → ℕ := fun j => c (j+1)-c j
  let value : ℕ → ℝ := fun j => block E (c j) (len j) (u (j+1)) (u j)
  change ∏ j ∈ Finset.range k, value j ≤ _
  apply positive_density_product_gap (Finset.range k) len value n L hτ hκ hκ₁ hδ hcutoff
  · simpa [len, h₀, hn] using gap_lengths_sum c k (fun j hj => (hmono j hj).le)
  · simpa using hd
  · intro j hj
    exact Nat.cast_nonneg _
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have heq : c j + len j = c (j+1) := Nat.add_sub_of_le (hmono j hj').le
    exact block_le_theta Rep hτ C hr (ha j hj'.le).1
      (heq ▸ (show Productive E n t (c (j+1)) (u (j+1)) from (ha (j+1) (by omega)).2))
  · intro j hj hm
    have hj' := Finset.mem_range.mp hj
    have heq : c j + len j = c (j+1) := Nat.add_sub_of_le (hmono j hj').le
    have hv : Productive E n t (c j + len j) (u (j+1)) := by
      rw [heq]
      exact (ha (j+1) (by omega)).2
    exact hshort (len j) hm (Nat.sub_pos_of_lt (hmono j hj')) _
      (block_le_theta Rep hτ C hr (ha j hj'.le).1 hv)




/-- Finset version. The density refers to distinct cuts among the n+1
    possible times, and every listed cut has exactly one active state. -/
theorem singleton_density_gap {H : Type*} [Fintype H] {r : A → A → Prop}
    {τ δ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hr : ∀ a, r a a) (hτ : 0 < τ) (hconj : ConjugateAbove τ) (hδ : 0 < δ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (S : Type uS) [Fintype S] (E : Edges A S) (n : ℕ) (s t : S), Code r E n s t →
      ∀ cuts : Finset ℕ, 0 ∈ cuts → n ∈ cuts → (∀ i ∈ cuts, i ≤ n) →
      δ * (n+1 : ℝ) ≤ (cuts.card : ℝ) →
      (∀ i ∈ cuts, ∃! v, Active E n s t i v) →
      (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ C * R^n := by
  classical
  obtain ⟨C, R, hC, hR, hRτ, hmarked⟩ :=
    singleton_density_gap_marked.{uS} Rep hr hτ hconj hδ
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro S _ E n s t hcode cuts h₀ hn hcuts hd hu
  have hpos := Finset.card_pos.mpr (show cuts.Nonempty from ⟨0,h₀⟩)
  let k := cuts.card - 1
  have hk : cuts.card = k + 1 := by dsimp [k]; omega
  let c : ℕ → ℕ := fun j =>
    if hj : j < cuts.card then cuts.orderEmbOfFin rfl ⟨j,hj⟩ else n
  have hc_mem : ∀ j ≤ k, c j ∈ cuts := by
    intro j hj
    have h : j < cuts.card := by omega
    simp [c,h, Finset.orderEmbOfFin_mem]
  have hc₀ : c 0 = 0 := by
    simp only [c, dite_eq_left hpos, Finset.orderEmbOfFin_zero rfl hpos]
    exact Nat.eq_zero_of_le_zero (Finset.min'_le cuts 0 h₀)
  have hcₙ : c k = n := by
    have h : k < cuts.card := by omega
    simp only [c, dite_eq_left h, k, Finset.orderEmbOfFin_last rfl hpos]
    exact le_antisymm (hcuts _ (Finset.max'_mem _ _)) (Finset.le_max' cuts _ hn)
  have hc_mono : ∀ j < k, c j < c (j+1) := by
    intro j hj
    have h₁ : j < cuts.card := by omega
    have h₂ : j+1 < cuts.card := by omega
    simpa only [c, dite_eq_left h₁, dite_eq_left h₂] using
      (cuts.orderEmbOfFin rfl).strictMono (show (⟨j,h₁⟩ : Fin cuts.card) < ⟨j+1,h₂⟩ from Nat.lt_succ_self j)
  let u : ℕ → S := fun j => if hj : j ≤ k then (hu (c j) (hc_mem j hj)).choose else s
  have hau : ∀ j ≤ k, Active E n s t (c j) (u j) := by
    intro j hj
    simpa only [u, dite_eq_left hj] using (hu (c j) (hc_mem j hj)).choose_spec.1
  have huu : ∀ j ≤ k, ∀ v, Active E n s t (c j) v → v = u j := by
    intro j hj v hv
    simpa only [u, dite_eq_left hj] using (hu (c j) (hc_mem j hj)).choose_spec.2 v hv
  apply hmarked S E n k s t hcode c u hc₀ hcₙ hc_mono _ hau huu
  rwa [hk, Nat.cast_add, Nat.cast_one] at hd

end Width


