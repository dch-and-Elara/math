import Blocks.Counting

namespace Journal.Blocks

def Support.empty : Support := ⟨false, false, false, false, false, false⟩

def Support.full : Support := ⟨true, true, true, true, true, true⟩

def Support.capacity (k : Nat) (s : Support) : Nat :=
  size fun e => if s.has e then multiplicity k e else 0

theorem Support.counts_apply (s : Support) (e : EdgeType) :
    s.counts e = if s.has e then 1 else 0 := rfl

/-- The maximum load on a proper nonempty support is strictly below
the density line. The finite split is on the six edge types, with k arbitrary. -/
theorem Support.capacity_lt_of_partial (s : Support) (k : Nat) (hk : 2 ≤ k)
    (hne : s ≠ .empty) (hfull : s ≠ .full) :
    s.capacity k < k * s.rank := by
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f
  all_goals
    first
    | exact (hne rfl).elim
    | exact (hfull rfl).elim
    | (simp [Support.capacity, Support.rank, Support.counts_apply, Support.has,
        Support.triangle, size, multiplicity]; omega)

theorem size_le_of_counts_le {n m : Counts} (h : ∀ e, n e ≤ m e) : size n ≤ size m := by
  have h12 := h .e12
  have h13 := h .e13
  have h23 := h .e23
  have h34 := h .e34
  have h24 := h .e24
  have h14 := h .e14
  unfold size
  omega

theorem counts_eq_of_size_eq {n m : Counts} (h : ∀ e, n e ≤ m e)
    (hs : size n = size m) : n = m := by
  have h12 := h .e12
  have h13 := h .e13
  have h23 := h .e23
  have h34 := h .e34
  have h24 := h .e24
  have h14 := h .e14
  unfold size at hs
  funext e
  cases e <;> omega

theorem size_le_support_capacity {k : Nat} (n : Counts) (h : ∀ e, n e ≤ multiplicity k e) :
    size n ≤ (Support.ofCounts n).capacity k := by
  apply size_le_of_counts_le
  intro e
  rw [Support.has_ofCounts]
  simp only [decide_eq_true_eq]
  split
  · exact h e
  · omega

private theorem full_size (k : Nat) (hk : 2 ≤ k) : size (multiplicity k) = k * 3 := by
  simp [size, multiplicity]
  omega

theorem g_density {k : Nat} (hk : 2 ≤ k) (n : Counts)
    (hbounded : ∀ e, n e ≤ multiplicity k e) :
    size n ≤ k * gRank n ∧ (size n = k * gRank n ↔ size n = 0 ∨ n = multiplicity k) := by
  let s := Support.ofCounts n
  change size n ≤ k * s.rank ∧ (size n = k * s.rank ↔ size n = 0 ∨ n = multiplicity k)
  have htotal := full_size k hk
  have hpositive (e : EdgeType) : 0 < multiplicity k e := by cases e <;> simp [multiplicity] <;> omega
  by_cases he : s = .empty
  · have hw := size_le_support_capacity n hbounded
    change size n ≤ s.capacity k at hw
    rw [he] at hw ⊢
    have hsize : size n = 0 := by
      change size n ≤ 0 at hw
      omega
    simp [hsize, show Support.empty.rank = 0 from rfl]
  · by_cases hf : s = .full
    · rw [hf, show Support.full.rank = 3 from rfl, ← htotal]
      have hnpos : 0 < size n := by
        have hz := congrArg (fun x : Support => x.has .e12) hf
        change (Support.ofCounts n).has .e12 = true at hz
        simp only [Support.has_ofCounts, decide_eq_true_eq] at hz
        unfold size
        omega
      exact ⟨size_le_of_counts_le hbounded, fun h => Or.inr (counts_eq_of_size_eq hbounded h),
        fun h => h.elim (fun hz => (Nat.ne_of_gt hnpos hz).elim) (fun h => congrArg size h)⟩
    · have hl := Nat.lt_of_le_of_lt (size_le_support_capacity n hbounded)
        (s.capacity_lt_of_partial k hk he hf)
      refine ⟨Nat.le_of_lt hl, fun h => (Nat.ne_of_lt hl h).elim, ?_⟩
      intro h
      rcases h with hz | hm
      · have hn (e : EdgeType) : n e = 0 := by
          unfold size at hz
          cases e <;> omega
        exact (he (by simp [s, Support.ofCounts, Support.ofFn, hn, Support.empty])).elim
      · exact (hf (by simp [s, hm, Support.ofCounts, Support.ofFn, hpositive, Support.full])).elim

/-- The integer deficit used in the manuscript whenever a block is nonempty and partial. -/
theorem g_density_deficit {k : Nat} (hk : 2 ≤ k) (n : Counts)
    (hbounded : ∀ e, n e ≤ multiplicity k e) (hne : 0 < size n) (hproper : n ≠ multiplicity k) :
    size n + 1 ≤ k * gRank n := by
  obtain ⟨hl, he⟩ := g_density hk n hbounded
  have hneq : size n ≠ k * gRank n := fun h => ((he.mp h).resolve_right hproper) |> Nat.ne_of_gt hne
  omega

#print axioms Journal.Blocks.Support.capacity_lt_of_partial
#print axioms Journal.Blocks.g_density
#print axioms Journal.Blocks.g_density_deficit

end Journal.Blocks
