import Width.SmallGuard
import Width.Singleton
import Width.CutCounting
import Width.NearStationary
import Mathlib.Data.Finset.Sort

open scoped Matrix BigOperators

namespace Width

variable {A S : Type*} [Fintype A] [Fintype S] {E : Edges A S} {n : ℕ} {s t : S}

theorem cut_nonempty_of_accepted [Nonempty (AcceptedWord E n s t)] {i : ℕ} (hi : i ≤ n) :
    Nonempty (CutState E n s t i) := by
  obtain ⟨a,⟨p,_⟩⟩ := ‹Nonempty (AcceptedWord E n s t)›
  let w := List.ofFn p.val
  have hw : w.length = n := List.length_ofFn
  have hP : Walk E 0 s (w.take i ++ w.drop i) t := by
    rw [List.take_append_drop]
    exact p.property
  obtain ⟨u,ha,hb⟩ := walk_split hP
  have hlen : (w.take i).length = i := by simp [hw, Nat.min_eq_left hi]
  exact ⟨⟨u,⟨w.take i,hlen,ha⟩,⟨w.drop i,by simp [hw,Nat.add_sub_of_le hi],
    by simpa [hlen] using hb⟩⟩⟩

section Graph

variable {r : A → A → Prop} (C : Code r E n s t) (hr : ∀ a, r a a)

noncomputable def liftedPrefix (i W : ℕ) (h : Fintype.card (CutState E n s t i) ≤ W) :
    GuardCoordinates W → ℝ :=
  putBlock (smallGuardOf C hr i W h) (prefixCounts i ∘ (cutIso C hr i W h).symm)

theorem liftedPrefix_nonneg (i W : ℕ) (h : Fintype.card (CutState E n s t i) ≤ W)
    (u : GuardCoordinates W) : 0 ≤ liftedPrefix C hr i W h u := by
  unfold liftedPrefix putBlock
  split
  · exact (prefixCounts_pos _).le
  · rfl

theorem liftedPrefix_value (i W : ℕ) (h : Fintype.card (CutState E n s t i) ≤ W) :
    (smallGauge W).V (liftedPrefix C hr i W h) = ThetaGauge.W (cutGuard (E := E) (n := n) (s := s) (t := t) r i) (prefixCounts i) := by
  let g := smallGuardOf C hr i W h
  let f := prefixCounts i ∘ (cutIso C hr i W h).symm
  let N : ∀ g : SmallGuard W, (g.States → ℝ) → ℝ := fun g => ThetaGauge.W g.rel
  change maxGauge N (putBlock g f) = _
  exact (maxGauge_putBlock N (fun g => ThetaGauge.W_zero g.rel g.ne_of_rel) g f
    (ThetaGauge.W_nonneg g.rel g.ne_of_rel f)).trans
      (W_relabel _ _ _ (cutIso_rel C hr i W h) _)

theorem liftedPrefix_step (u₀ : CutState E n s t 0) {i j W : ℕ} (hij : i < j)
    (hi : Fintype.card (CutState E n s t i) ≤ W)
    (hj : Fintype.card (CutState E n s t j) ≤ W) :
    ((smallWord C hr hij hi hj).entries.map blockRingHom) *ᵥ liftedPrefix C hr i W hi =
      liftedPrefix C hr j W hj := by
  let g := smallGuardOf C hr i W hi
  let h := smallGuardOf C hr j W hj
  let M : Matrix h.States g.States ℕ := fun v u =>
    activeBlock E n s t i j ((cutIso C hr j W hj).symm v) ((cutIso C hr i W hi).symm u)
  change (liftBlock M).map blockRingHom *ᵥ putBlock g (prefixCounts i ∘ (cutIso C hr i W hi).symm) =
    putBlock h (prefixCounts j ∘ (cutIso C hr j W hj).symm)
  rw [liftBlock_map, liftBlock_mulVec, getBlock_putBlock_same]
  congr 1
  change (fun v u => ((activeBlock E n s t i j).map blockRingHom)
    ((cutIso C hr j W hj).symm v) ((cutIso C hr i W hi).symm u)) *ᵥ
      (prefixCounts i ∘ (cutIso C hr i W hi).symm) = _
  rw [mulVec_relabel,prefixCounts_step u₀ hij.le]

theorem liftedPrefix_pos (i W : ℕ) (h : Fintype.card (CutState E n s t i) ≤ W)
    (u : CutState E n s t i) : 0 < (smallGauge W).V (liftedPrefix C hr i W h) := by
  rw [liftedPrefix_value]
  exact (prefixCounts_pos u).trans_le (by
    simpa only [abs_of_nonneg (prefixCounts_pos u).le] using
      ThetaGauge.abs_apply_le_W (cutGuard r i) (cutGuard_irreflexive C hr i) (prefixCounts i) u)

theorem liftedPrefix_start (W : ℕ) (h : Fintype.card (CutState E n s t 0) ≤ W)
    (u : CutState E n s t 0) : (smallGauge W).V (liftedPrefix C hr 0 W h) = 1 := by
  rw [liftedPrefix_value, theta_of_singleton _ (cutGuard_irreflexive C hr 0) _ u
    (prefixCounts_pos u).le, prefixCounts_start]

theorem liftedPrefix_finish (W : ℕ) (h : Fintype.card (CutState E n s t n) ≤ W)
    (u : CutState E n s t n) :
    (smallGauge W).V (liftedPrefix C hr n W h) = Fintype.card (AcceptedWord E n s t) := by
  let : Subsingleton (CutState E n s t n) := finish_subsingleton
  rw [liftedPrefix_value, theta_of_singleton _ (cutGuard_irreflexive C hr n) _ u
    (prefixCounts_pos u).le, prefixCounts_finish C]

theorem liftedPrefix_start_at (i W : ℕ) (hi : i = 0)
    (h : Fintype.card (CutState E n s t i) ≤ W)
    (u : CutState E n s t 0) : (smallGauge W).V (liftedPrefix C hr i W h) = 1 := by
  subst i
  exact liftedPrefix_start C hr W h u

theorem liftedPrefix_finish_at (i W : ℕ) (hi : i = n)
    (h : Fintype.card (CutState E n s t i) ≤ W)
    (u : CutState E n s t n) :
    (smallGauge W).V (liftedPrefix C hr i W h) = Fintype.card (AcceptedWord E n s t) := by
  subst i
  exact liftedPrefix_finish C hr W h u

set_option maxHeartbeats 500000 in
noncomputable def graphRun [Nonempty (AcceptedWord E n s t)]
    {H : Type*} [Fintype H] {τ δ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hτ : 0 < τ) (W k : ℕ) (cut : ℕ → ℕ)
    (h₀ : cut 0 = 0) (hn : cut k = n)
    (hmono : ∀ j < k, cut j < cut (j+1))
    (hcuts : ∀ j ≤ k, cut j ≤ n)
    (hnarrow : ∀ j ≤ k, Fintype.card (CutState E n s t (cut j)) ≤ W)
    (hd : δ*(n+1 : ℝ) ≤ (k : ℝ)+1) :
    CompressedRun (Fintype.card A) τ (smallGauge W) δ := by
  classical
  let src : CutState E n s t 0 := Classical.choice start_active_of_nonempty
  let dst : CutState E n s t n := Classical.choice finish_active_of_nonempty
  let p : ℕ → GuardCoordinates W → ℝ := fun j =>
    if hj : j ≤ k then liftedPrefix C hr (cut j) W (hnarrow j hj)
    else liftedPrefix C hr (cut 0) W (hnarrow 0 (Nat.zero_le _))
  let labelAt (j : ℕ) (hj : j < k) : ValidGap (Fintype.card A) τ (smallGauge W) :=
    ⟨smallWord C hr (hmono j hj) (hnarrow j hj.le) (hnarrow (j+1) (by omega)),
      smallWord_contract C hr Rep hτ (hmono j hj) _ _⟩
  let ell : ℕ → ValidGap (Fintype.card A) τ (smallGauge W) := fun j =>
    if hj : j < k then labelAt j hj else ValidGap.zeroLabel _ _ _
  have he (j : ℕ) (hj : j < k) :
      (ell j).val = smallWord C hr (hmono j hj) (hnarrow j hj.le) (hnarrow (j+1) (by omega)) := by
    have hchoose : ell j = labelAt j hj := dite_eq_left hj
    exact congrArg (fun g : ValidGap (Fintype.card A) τ (smallGauge W) => g.val) hchoose
  have hp (j : ℕ) (hj : j ≤ k) : p j = liftedPrefix C hr (cut j) W (hnarrow j hj) :=
    dite_eq_left hj
  refine {
    length := n
    cardinality := Fintype.card (AcceptedWord E n s t)
    count := k
    label := ell
    state := p
    state_nonneg := ?_
    state_positive := ?_
    step := ?_
    total_length := ?_
    density := hd
    start := ?_
    finish := ?_ }
  · intro j u
    by_cases hj : j ≤ k
    · rw [hp j hj]
      exact liftedPrefix_nonneg C hr _ _ _ u
    · rw [show p j = liftedPrefix C hr (cut 0) W (hnarrow 0 (Nat.zero_le _)) from dite_eq_right hj]
      exact liftedPrefix_nonneg C hr _ _ _ u
  · intro j
    by_cases hj : j ≤ k
    · obtain ⟨u⟩ := cut_nonempty_of_accepted (E := E) (s := s) (t := t) (hcuts j hj)
      simpa [p,hj] using liftedPrefix_pos C hr _ _ (hnarrow j hj) u
    · obtain ⟨u⟩ := cut_nonempty_of_accepted (E := E) (s := s) (t := t) (hcuts 0 (Nat.zero_le _))
      simpa [p,hj] using liftedPrefix_pos C hr _ _ (hnarrow 0 (Nat.zero_le _)) u
  · intro j hj
    rw [he j hj, hp j hj.le, hp (j+1) (Nat.succ_le_of_lt hj)]
    exact liftedPrefix_step C hr src (hmono j hj) (hnarrow j hj.le) (hnarrow (j+1) (by omega))
  · trans ∑ j ∈ Finset.range k, (cut (j+1)-cut j)
    · apply Finset.sum_congr rfl
      intro j hj
      rw [he j (Finset.mem_range.mp hj)]
      rfl
    · simpa [h₀,hn] using gap_lengths_sum cut k (fun j hj => (hmono j hj).le)
  · rw [hp 0 (Nat.zero_le k)]
    exact liftedPrefix_start_at C hr (cut 0) W h₀ (hnarrow 0 (Nat.zero_le _)) src
  · rw [hp k le_rfl]
    exact liftedPrefix_finish_at C hr (cut k) W hn (hnarrow k le_rfl) dst

end Graph

end Width





