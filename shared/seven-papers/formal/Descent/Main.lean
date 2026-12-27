import Descent.Coordinates
import Descent.DyadicArchive
import Descent.OddArchive
import Descent.Selection

namespace Seven.Descent

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The unpacked input rows, retaining the run and the original order. -/
def rowsAt (accept : ℕ → Bool) : List (Run × LocalRow) :=
  Archive.allRuns.flatMap fun r =>
    (r.localRows.filter fun row => accept row.place).map fun row => (r,row)

theorem real_coverage :
    rowsAt (· == 0) = Archive.allRuns.map (fun r => (r,r.realRow)) := by rfl

theorem dyadic_coverage :
    rowsAt (· == 2) =
      DyadicArchive.rows.map (fun c => (c.run,c.run.localRows[c.index])) := by rfl

theorem odd_coverage :
    rowsAt (fun p => p != 0 && p != 2) =
      OddArchive.rows.map (fun c => (c.run,c.run.localRows[c.index])) := by rfl

theorem row_count : (rowsAt (fun _ => true)).length = 136 := by rfl

/-- Each mask table is tied to the relevant inputs by the corresponding calculation. -/
inductive MaskSource : Run → LocalRow → List ℕ → List ℕ → List ℕ → Prop where
  | real (r : Run) (roots : List ℝ) (hr : RealFrame r.side roots) :
    MaskSource r r.realRow
      (r.realRow.witnesses.map fun w => signMask roots (w.representativeCoeffs r.twist r.side.theta))
      (r.generators.map (signMask roots)) (r.labels.map (signMask roots))
  | dyadic (c : DyadicArchive.CheckedRow) (hc : c ∈ DyadicArchive.rows) {w g l : List ℕ}
      (hm : c.certificate.masks c.place c.run c.run.localRows[c.index] = some (w,g,l)) :
    MaskSource c.run c.run.localRows[c.index] w g l
  | odd (c : OddArchive.CheckedRow) (hc : c ∈ OddArchive.rows) {w g l : List ℕ}
      (hm : c.certificate.masks c.place c.run c.run.localRows[c.index] = some (w,g,l)) :
    MaskSource c.run c.run.localRows[c.index] w g l

theorem archived_projections {r : Run} (hr : r ∈ Archive.allRuns) {row : LocalRow}
    (hrow : row ∈ r.localRows) :
    ∃ w g l, MaskSource r row w g l ∧ Projected row w g l := by
  have mem (accept : ℕ → Bool) (h : accept row.place = true) :
      (r,row) ∈ rowsAt accept :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨hrow,h⟩,rfl⟩⟩
  by_cases h0 : row.place = 0
  · have hx := mem (· == 0) (by simp [h0])
    rw [real_coverage] at hx
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨roots,hf,hp⟩ := archived_real_rows_sound ht
    exact ⟨_,_,_,.real _ roots hf,hp⟩
  by_cases h2 : row.place = 2
  · have hx := mem (· == 2) (by simp [h2])
    rw [dyadic_coverage] at hx
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨w,g,l,hm,hp⟩ := c.sound.2.2
    exact ⟨w,g,l,.dyadic c hc hm,hp⟩
  · have hx := mem (fun p => p != 0 && p != 2) (by simp [h0,h2])
    rw [odd_coverage] at hx
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨w,g,l,hm,hp⟩ := c.sound.2.2
    exact ⟨w,g,l,.odd c hc hm,hp⟩

/-- Every Boolean selection in every archived twist is tested by the local
    arithmetic mask calculations, then by membership in the witness spans. -/
theorem archived_mask_kernel {r : Run} (hr : r ∈ Archive.allRuns)
    (f : Fin r.columns.length → Bool) :
    evalColumns r.columns f = 0 ↔ ∀ row ∈ r.localRows,
      ∃ w g l, MaskSource r row w g l ∧ Projected row w g l ∧
        evalList g (List.ofFn f) ∈ spanOf w := by
  have hc := List.all_eq_true.mp Archive.allRuns_checked r hr
  rw [evalColumns_ofFn,Run.zero_iff_rows hc]
  constructor
  · intro h row hrow
    obtain ⟨w,g,l,hs,hp⟩ := archived_projections hr hrow
    exact ⟨w,g,l,hs,hp,(hp.selection _).mp (h row hrow)⟩
  · intro h row hrow
    obtain ⟨_,_,_,_,hp,hm⟩ := h row hrow
    exact (hp.selection _).mpr hm

#print axioms Archive.allRuns_checked
#print axioms check_contains_points
#print axioms Witness.quadratic_representative_norm
#print axioms archived_real_rows_sound
#print axioms OddValue.normalized
#print axioms eulerBit_sound
#print axioms DyadicValue.identity_sound
#print axioms dyadic_model_root
#print axioms dyadic_uniformizer_relation
#print axioms mumford_label19
#print axioms mumford_label79
#print axioms OddArchive.rows
#print axioms DyadicArchive.rows
#print axioms archived_projections
#print axioms Projected.exhaust
#print axioms archived_mask_kernel
#print axioms archived_solution_counts
#print axioms kummerCount_of_exact_matrix

end Seven.Descent
