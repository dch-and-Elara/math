import Network.WindowTables
import Network.DigitLift

namespace Network

open MeasureTheory Finset

variable {s n : ℕ} {a d : Fin s → ℕ} {b : Fin n → ℕ} (G : Topology s n)
    (f : Discrete G d b 2 2) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K : Set ℝ} (T : SeparatedPartitions K)

structure ChunkSchedule (μ : Measure ℝ) (a : Fin s → ℕ) (m : ℕ) (ε : ℝ) where
  enc : ∀ j : ℕ, ∀ i, (Fin (a i) → Fin (T.size (j*m))) → Digits 2 (d i)
  bad : ℕ → Set (Source a)
  step : ∀ j, ChunkCode G f T μ a (j*m) ε
    (fun i x y => j = 0 ∨ sameParent T ((j-1)*m) i x y) (enc j) (bad j)

/-- The initial partition is explicitly transmitted, including when it has
    multiple cells. Subsequent depths use the conditional entropy budget. -/
theorem make_schedule (hμ : μ Kᶜ = 0) (m : ℕ) {δ r : ℝ} (hδ : 0 < δ)
    (hr : ∀ l, windowEntropy T μ l m * Real.log 2 + δ ≤ r)
    (hstart : ∀ i, (T.size 0)^(a i) ≤ 2^(d i))
    (hbudget : ∀ i, Real.exp (a i * r) ≤ (2 : ℝ)^(d i)) :
    Nonempty (ChunkSchedule G f T μ a m (chunkRisk T m δ a + binaryBlockError G f)) := by
  classical
  have h (j : ℕ) : ∃ e bad, ChunkCode G f T μ a (j*m)
      (chunkRisk T m δ a + binaryBlockError G f)
      (fun i x y => j = 0 ∨ sameParent T ((j-1)*m) i x y) e bad := by
    cases j with
    | zero =>
      rw [zero_mul]
      have hE (i : Fin s) : Nonempty ((Fin (a i) → Fin (T.size 0)) ↪ Digits 2 (d i)) :=
        Function.Embedding.nonempty_of_card_le (by
          simpa only [Digits, Fintype.card_fun, Fintype.card_fin] using hstart i)
      exact chunk_translate G f T 0 _ _ (fun i => (hE i).some) ∅ MeasurableSet.empty
        (by rw [measureReal_empty]; exact chunkRisk_nonneg T m δ a)
        (fun i _ _ _ _ _ _ _ h => (hE i).some.injective h)
    | succ j =>
      rw [Nat.succ_mul, Nat.succ_sub_one]
      obtain ⟨e,bad,hm,hb,hs,hi⟩ := window_table G f T hμ (j*m) m hδ (hr _) hbudget
      exact ⟨e,bad,hm,hb,hs,fun i x y hx hy hxb hyb hp => hi i x y hx hy hxb hyb
        (hp.resolve_left (Nat.succ_ne_zero j))⟩
  choose e bad he using h
  exact ⟨⟨e,bad,he⟩⟩

theorem discreteWanted_unique {v : Fin n} {i j : Fin s} (hi : G.demand v = some i)
    (hj : G.demand v = some j) (x : BinarySources d) :
    discreteWanted G (b := b) (M := 2) hi x = discreteWanted G hj x := by
  have he := Option.some.inj (hi.symm.trans hj)
  subst j
  rfl

namespace ChunkSchedule

omit [IsProbabilityMeasure μ]

variable {G f T} {m : ℕ} {ε : ℝ} (S : ChunkSchedule G f T μ a m ε)

def messages (x : Source a) (j : ℕ) : BinarySources d :=
  fun i => S.enc j i (wordLabel (T.label (j*m)) (x i))

def rejected (J : ℕ) : Set (Source a) := ⋃ j ∈ range (J+1), S.bad j

def Good (J : ℕ) (x : Source a) : Prop := Supported K x ∧ x ∉ S.rejected J

theorem measurable_rejected (J : ℕ) : MeasurableSet (S.rejected J) :=
  MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (S.step j).1

theorem rejection_bound (J : ℕ) : (iidSource μ a).real (S.rejected J) ≤ (J+1 : ℕ) * ε := by
  refine (measureReal_biUnion_finset_le (range (J+1)) S.bad).trans ?_
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range (J+1)) (fun j _ => (S.step j).2.1)

theorem good_step {x : Source a} {J j : ℕ} (hx : S.Good J x) (hj : j ≤ J) : x ∉ S.bad j :=
  fun h => hx.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega), h⟩⟩)

theorem good_decode {x : Source a} {J j : ℕ} (hx : S.Good J x) (hj : j ≤ J)
    {v : Fin n} {i : Fin s} (hv : G.demand v = some i) :
    run G f (S.messages x j) v = discreteWanted G hv (S.messages x j) := by
  let u : DemandGate G := ⟨v,by simp [hv]⟩
  exact ((S.step j).2.2.1 x (S.good_step hx hj) u).trans
    (discreteWanted_unique G (demandGroup_spec G u) hv _)

/-- Prefix equality of the observed discrete terminal words implies equality
    of the fine labels, by induction through the true parent contexts. -/
theorem recover {x y : Source a} {J j : ℕ} (hx : S.Good J x) (hy : S.Good J y)
    {v : Fin n} {i : Fin s} (hv : G.demand v = some i) (hj : j ≤ J)
    (h : ∀ l ≤ j, run G f (S.messages x l) v = run G f (S.messages y l) v) :
    wordLabel (T.label (j*m)) (x i) = wordLabel (T.label (j*m)) (y i) := by
  induction j with
  | zero =>
    apply (S.step 0).2.2.2 i x y hx.1 hy.1 (S.good_step hx hj) (S.good_step hy hj) (Or.inl rfl)
    have hh := congrArg (demandLabels G hv) (h 0 le_rfl)
    rw [S.good_decode hx hj hv, S.good_decode hy hj hv, demandLabels_wanted,
      demandLabels_wanted] at hh
    exact hh
  | succ j ih =>
    apply (S.step (j+1)).2.2.2 i x y hx.1 hy.1 (S.good_step hx hj) (S.good_step hy hj)
      (Or.inr (ih (by omega) fun l hl => h l (by omega)))
    have hh := congrArg (demandLabels G hv) (h (j+1) le_rfl)
    rw [S.good_decode hx hj hv, S.good_decode hy hj hv, demandLabels_wanted,
      demandLabels_wanted] at hh
    exact hh

end ChunkSchedule

#print axioms Network.make_schedule
#print axioms Network.ChunkSchedule.recover

end Network
