import Descent.KummerBridge
import Descent.Archive

namespace Seven.Descent

theorem mem_fold (xs s : List ℕ) (hs : SpanLaw s) :
    ∀ x ∈ xs, x ∈ xs.foldl extendSpan s := by
  induction xs generalizing s with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · apply (prefix_fold (extendSpan s x) ys).subset
      unfold extendSpan
      split
      · assumption
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨0,hs.zero,Nat.xor_zero x⟩)
    · exact ih _ (hs.extend y) x hx

/-- A sum of selected generator masks has vanishing quotient if and only if it
    belongs to the image spanned by the supplied witness masks. -/
theorem Projected.selection {row : LocalRow} {w g l : List ℕ}
    (h : Projected row w g l) (bits : List Bool) :
    evalList row.quotient bits = 0 ↔ evalList g bits ∈ spanOf w := by
  let full := g.foldl extendSpan (spanOf w)
  let q := quotientCoordinate full row.dimension
  have h0 := ((spanLaw w).fold g).zero
  have hq : q 0 = 0 := (h.zeroIff _ h0).mpr (spanLaw w).zero
  have aux (xs : List ℕ) (hx : xs ⊆ full) (bs : List Bool) :
      evalList xs bs ∈ full ∧ q (evalList xs bs) = evalList (xs.map q) bs := by
    induction xs generalizing bs with
    | nil => exact ⟨h0,hq⟩
    | cons x xs ih =>
      cases bs with
      | nil => exact ⟨h0,hq⟩
      | cons b bs =>
        obtain ⟨hm,he⟩ := ih (fun _ hy => hx (List.mem_cons_of_mem x hy)) bs
        cases b
        · simpa [evalList] using And.intro hm he
        · obtain ⟨hh,ha⟩ := h.add x (hx (by simp)) _ hm
          change q _ = q x ^^^ q _ at ha
          rw [he] at ha
          simpa [evalList] using And.intro hh ha
  obtain ⟨hm,he⟩ := aux g (fun _ => mem_fold g _ (spanLaw w) _) bits
  rw [← h.quotient, ← he]
  exact h.zeroIff _ hm

/-- Sharp finite upper bounds are enough to turn the certified local inclusion
    into equality. The bound on the true image is a separate arithmetic input. -/
theorem Projected.exhaust {row : LocalRow} {w g l : List ℕ}
    (h : Projected row w g l) (image : Finset ℕ)
    (contained : ∀ x ∈ spanOf w, x ∈ image)
    (bound : image.card ≤ 2^row.dimension) : image = (spanOf w).toFinset := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact fun x hx => contained x (List.mem_toFinset.mp hx)
  · rw [List.toFinset_card_of_nodup (spanLaw w).nodup, h.witnessCount]
    exact bound

theorem evalColumns_ofFn (xs : List ℕ) (f : Fin xs.length → Bool) :
    evalColumns xs f = evalList xs (List.ofFn f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change evalColumns (x::xs) f = evalList (x::xs) (List.ofFn (n := xs.length + 1) f)
    rw [evalColumns,List.ofFn_succ,evalList,ih]

/-- All bytes are interpreted in the precise place order of the input file. -/
theorem Run.zero_iff_rows {r : Run} (hc : r.check = true) (bits : List Bool) :
    evalList r.columns bits = 0 ↔ ∀ row ∈ r.localRows, evalList row.quotient bits = 0 := by
  let xs := (List.range r.generators.length).map fun i =>
    r.localRows.map fun row => row.quotient[i]?.getD 0
  have hx : r.columns = xs.map pack := by simp [Run.columns,xs,Function.comp_def]
  have hlen : ∀ l ∈ xs, l.length = r.localRows.length := by simp [xs]
  have hb : ∀ l ∈ xs, ∀ n ∈ l, n < 256 := by
    intro l hl n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hn
    have h := List.all_eq_true.mp hc row hr
    have hq := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).2).2).1
    have hlt : i < row.quotient.length := by
      rw [(check_row_dimension hc hr).2]
      exact List.mem_range.mp hi
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact of_decide_eq_true (List.all_eq_true.mp hq _ (List.getElem_mem _))
  rw [hx, packed_search_zero xs _ hlen hb]
  have hrow (k : Fin r.localRows.length) :
      xs.map (fun l => l[k.val]?.getD 0) = r.localRows[k].quotient := by
    have hl := (check_row_dimension hc (List.getElem_mem (l := r.localRows) k.isLt)).2
    simp only [xs, List.map_map, Function.comp_def, List.getElem?_map,
      List.getElem?_eq_getElem k.isLt, Option.map_some, Option.getD_some]
    rw [← hl]
    apply List.ext_getElem (by simp)
    intro i _ hi
    change i < r.localRows[k.val].quotient.length at hi
    simp [List.getElem?_eq_getElem hi]
  simp only [hrow]
  constructor
  · intro h row hr
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
    exact h ⟨i,hi⟩
  · exact fun h i => h _ (List.getElem_mem _)

open Seven.Tower.Matrix

theorem archived_solution_counts {r : Run} (hr : r ∈ Archive.allRuns) :
    Fintype.card (Solutions r.columns 0) = 2^r.nullity := by
  rw [card_solutions]
  simp only [Archive.allRuns,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Archive.J0_matrix]; exact J0_solutions
  · rw [Archive.J1_matrix]; exact J1_solutions
  · rw [Archive.J2_matrix]; exact J2_solutions
  · rw [Archive.J3_matrix]; exact J3_solutions
  · rw [Archive.J4_matrix]; exact J4_solutions
  · rw [Archive.J5_matrix]; exact J5_solutions
  · rw [Archive.J6_matrix]; exact J6_solutions
  · rw [Archive.J7_matrix]; exact J7_solutions
  · rw [Archive.J8_matrix]; exact J8_solutions
  · rw [Archive.B0_matrix]; exact B0_solutions
  · rw [Archive.B1_matrix]; exact B1_solutions
  · rw [Archive.B2_matrix]; exact B2_solutions
  · rw [Archive.B3_matrix]; exact B3_solutions
  · rw [Archive.B4_matrix]; exact B4_solutions
  · rw [Archive.B5_matrix]; exact B5_solutions
  · rw [Archive.B6_matrix]; exact B6_solutions
  · rw [Archive.B7_matrix]; exact B7_solutions
  · rw [Archive.B8_matrix]; exact B8_solutions

end Seven.Descent
