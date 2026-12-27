import Blocks.Model

namespace Journal.Blocks

def sumFin {n : Nat} (f : Fin n → Nat) : Nat := (List.ofFn f).sum

@[simp] theorem sumFin_zero (f : Fin 0 → Nat) : sumFin f = 0 := by
  simp [sumFin]

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFin f = f 0 + sumFin (fun i => f i.succ) := by
  simp only [sumFin, List.ofFn_succ, List.sum_cons]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := congrArg sumFin (funext h)

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ f, sumFin_succ g, ih]
    omega

theorem sumFin_const (n a : Nat) : sumFin (fun _ : Fin n => a) = n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumFin_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ g]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (f i)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin_zero, sumFin_const, Nat.mul_zero]
  | succ m ih =>
    simp only [sumFin_succ (n := m), sumFin_add]
    rw [ih]

def indicator {α : Type} [DecidableEq α] (a b : α) : Nat := if a = b then 1 else 0

theorem sumFin_indicator {n : Nat} (i : Fin n) :
    sumFin (fun j => indicator j i) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [sumFin_succ]
      simp [indicator, Fin.succ_ne_zero, sumFin_const]
    · rw [sumFin_succ]
      simpa [indicator, Ne.symm (Fin.succ_ne_zero i')] using ih i'

theorem sumFin_pos_of_pos {n : Nat} (f : Fin n → Nat) (i : Fin n) (h : 0 < f i) :
    0 < sumFin f := by
  have hle : sumFin (fun j => indicator j i) ≤ sumFin f := by
    apply sumFin_le
    intro j
    by_cases he : j = i
    · subst j
      simpa [indicator] using Nat.succ_le_of_lt h
    · simp [indicator, he]
  rw [sumFin_indicator i] at hle
  omega

theorem sumFin_eq_const_pointwise {n a : Nat} (f : Fin n → Nat)
    (hle : ∀ i, f i ≤ a) (hsum : sumFin f = n * a) (i : Fin n) : f i = a := by
  have hfill : sumFin (fun j => f j + (a - f j)) = n * a := by
    rw [← sumFin_const n a]
    apply sumFin_congr
    intro j
    have := hle j
    omega
  rw [sumFin_add, hsum] at hfill
  have hi := hle i
  by_cases he : f i = a
  · exact he
  · have hpos := sumFin_pos_of_pos (fun j => a - f j) i (by omega)
    omega

/-- Part of one colour in a block, counted directly from the distinct edge labels. -/
def colourCounts {k m : Nat} (colour : Label k → Fin m) (c : Fin m) : Counts :=
  fun e => sumFin fun j => indicator c (colour ⟨e, j⟩)

theorem type_conservation {k m : Nat} (colour : Label k → Fin m) (e : EdgeType) :
    sumFin (fun c => colourCounts colour c e) = multiplicity k e := by
  unfold colourCounts
  rw [sumFin_swap]
  simp only [sumFin_indicator, sumFin_const, Nat.mul_one]

theorem matching_conservation {k m : Nat} (hk : 2 ≤ k) (colour : Label k → Fin m)
    (j : Matching) :
    sumFin (fun c => matchingSize (colourCounts colour c) j) = k := by
  cases j <;> simp only [matchingSize, sumFin_add, type_conservation, multiplicity] <;> omega

theorem size_conservation {k m : Nat} (hk : 2 ≤ k) (colour : Label k → Fin m) :
    sumFin (fun c => size (colourCounts colour c)) = k * 3 := by
  simp only [size, sumFin_add, type_conservation, multiplicity]
  omega

/-- Once G spends zero nullity in the block, all k colours have three edges. -/
theorem undamaged_size {k : Nat} (hk : 2 ≤ k) (colour : Label k → Fin k)
    (hg : ∀ c, gNullity (colourCounts colour c) = 0) (c : Fin k) :
    size (colourCounts colour c) = 3 :=
  sumFin_eq_const_pointwise _ (fun i => size_le_three_of_gNullity_eq_zero _ (hg i))
    (size_conservation hk colour) c

def IsStar (n : Counts) (v : Vertex) : Prop := n = (Support.star v).counts

def IsPath (n : Counts) : Prop :=
  n = (Support.ofCounts n).counts ∧ (Support.ofCounts n).isPath

theorem undamaged_star_or_path {k : Nat} (hk : 2 ≤ k) (colour : Label k → Fin k)
    (hg : ∀ c, gNullity (colourCounts colour c) = 0) (c : Fin k) :
    (∃ v, IsStar (colourCounts colour c) v) ∨ IsPath (colourCounts colour c) := by
  let n := colourCounts colour c
  obtain ⟨he, hs⟩ := forest_of_size_three n (undamaged_size hk colour hg c) (hg c)
  rcases Bool.or_eq_true_iff.mp hs with hstar | hpath
  · cases hc : (Support.ofCounts n).starCenter with
    | none => simp [hc] at hstar
    | some v =>
      exact Or.inl ⟨v, he.trans (congrArg Support.counts
        (((Support.ofCounts n).starCenter_eq_some_iff v).mp hc))⟩
  · exact Or.inr ⟨he, hpath⟩

theorem IsPath.exists_vertices {n : Counts} (h : IsPath n) :
    ∃ a b c d : Vertex, [a, b, c, d].Nodup ∧ n = (Support.path a b c d).counts := by
  obtain ⟨a, b, c, d, hd, hs⟩ := Support.path_witness h.2
  exact ⟨a, b, c, d, hd, h.1.trans (congrArg Support.counts hs)⟩

theorem IsPath.missing_matching {n : Counts} (h : IsPath n) :
    ∃ j, matchingSize n j = 0 := by
  have hd := (Support.path_defect _ h.2).1
  rw [← h.1] at hd
  rcases hd with h1 | h2 | h3
  · exact ⟨.j1, h1⟩
  · exact ⟨.j2, h2⟩
  · exact ⟨.j3, h3⟩

theorem IsPath.hNullity_eq_one {n : Counts} (h : IsPath n) : hNullity n = 1 := by
  have hd := (Support.path_defect _ h.2).2
  rwa [← h.1] at hd

theorem IsStar.matching_eq_one {n : Counts} {v : Vertex} (h : IsStar n v) (j : Matching) :
    matchingSize n j = 1 := by
  rw [show n = (Support.star v).counts from h]
  exact Support.star_matchingSize v j

/-- Counting the three single-copy triangle edges makes the star equations inconsistent. -/
theorem no_all_stars {k : Nat} (colour : Label k → Fin k) :
    ¬ ∀ c, ∃ v, IsStar (colourCounts colour c) v := by
  intro h
  let center : Fin k → Vertex := fun c => Classical.choose (h c)
  let slots : Vertex → Nat := fun v => sumFin fun c => indicator (center c) v
  have count_edge (e : EdgeType) :
      sumFin (fun c => colourCounts colour c e) =
        slots e.ends.1 + slots e.ends.2 := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro c
    have hc : colourCounts colour c = (Support.star (center c)).counts :=
      Classical.choose_spec (h c)
    rw [hc]
    generalize center c = v
    cases e <;> cases v <;> rfl
  have h12 : 1 = slots .v1 + slots .v2 := by
    simpa only [type_conservation, multiplicity, EdgeType.ends] using count_edge .e12
  have h13 : 1 = slots .v1 + slots .v3 := by
    simpa only [type_conservation, multiplicity, EdgeType.ends] using count_edge .e13
  have h23 : 1 = slots .v2 + slots .v3 := by
    simpa only [type_conservation, multiplicity, EdgeType.ends] using count_edge .e23
  omega

/-- One path and otherwise stars would leave one perfect matching underfilled. -/
theorem no_unique_path {k : Nat} (hk : 2 ≤ k) (colour : Label k → Fin k)
    (c : Fin k) (hc : IsPath (colourCounts colour c))
    (hothers : ∀ d, d ≠ c → ∃ v, IsStar (colourCounts colour d) v) : False := by
  obtain ⟨j, hj⟩ := hc.missing_matching
  have hlim : sumFin (fun d => matchingSize (colourCounts colour d) j + indicator d c)
      ≤ sumFin (fun _ : Fin k => 1) := by
    apply sumFin_le
    intro d
    by_cases he : d = c
    · subst d
      simp [hj, indicator]
    · obtain ⟨v, hv⟩ := hothers d he
      simp [hv.matching_eq_one j, indicator, he]
  rw [sumFin_add, sumFin_const, Nat.mul_one, matching_conservation hk colour j,
    sumFin_indicator] at hlim
  omega

theorem undamaged_two_paths {k : Nat} (hk : 2 ≤ k) (colour : Label k → Fin k)
    (hg : ∀ c, gNullity (colourCounts colour c) = 0) :
    ∃ c d, c ≠ d ∧ IsPath (colourCounts colour c) ∧ IsPath (colourCounts colour d) := by
  classical
  have hclass := undamaged_star_or_path hk colour hg
  have hp : ∃ c, IsPath (colourCounts colour c) := by
    apply Classical.byContradiction
    intro hn
    apply no_all_stars colour
    intro c
    exact (hclass c).resolve_right (fun h => hn ⟨c, h⟩)
  obtain ⟨c, hc⟩ := hp
  apply Classical.byContradiction
  intro hn
  apply no_unique_path hk colour c hc
  intro d hd
  exact (hclass d).resolve_right (fun he => hn ⟨c, d, Ne.symm hd, hc, he⟩)

theorem undamaged_costs_two {k : Nat} (hk : 2 ≤ k) (colour : Label k → Fin k)
    (hg : ∀ c, gNullity (colourCounts colour c) = 0) :
    2 ≤ sumFin (fun c => hNullity (colourCounts colour c)) := by
  obtain ⟨c, d, hcd, hc, hd⟩ := undamaged_two_paths hk colour hg
  have hle : sumFin (fun i => indicator i c + indicator i d) ≤
      sumFin (fun i => hNullity (colourCounts colour i)) := by
    apply sumFin_le
    intro i
    by_cases he : i = c
    · subst i
      simp [indicator, hcd, hc.hNullity_eq_one]
    · by_cases hf : i = d
      · subst i
        simp [indicator, he, hd.hNullity_eq_one]
      · simp [indicator, he, hf]
  rwa [sumFin_add, sumFin_indicator, sumFin_indicator] at hle

/-- One contracted block has no partition into k common forests. -/
theorem no_common_contracted_colouring {k : Nat} (hk : 2 ≤ k)
    (colour : Label k → Fin k) :
    ¬ (∀ c, gNullity (colourCounts colour c) = 0 ∧ hNullity (colourCounts colour c) = 0) := by
  intro h
  have ht := undamaged_costs_two hk colour (fun c => (h c).1)
  have hz : sumFin (fun c => hNullity (colourCounts colour c)) = 0 := by
    rw [sumFin_congr (fun c => (h c).2)]
    simp [sumFin_const]
  omega

#print axioms Journal.Blocks.no_all_stars
#print axioms Journal.Blocks.undamaged_two_paths
#print axioms Journal.Blocks.undamaged_costs_two
#print axioms Journal.Blocks.no_common_contracted_colouring

end Journal.Blocks
