import Descent.GlobalTwoDecode
import Descent.GlobalOddRows

namespace Seven.Descent.Global.Dya

open DyadicArchive Seven.Mumford
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private theorem checkJ0 :
    (J0row.witnessValues ++ J0row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkJ1 :
    (J1row.witnessValues ++ J1row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkJ2 :
    (J2row.witnessValues ++ J2row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkJ3 :
    (J3row.witnessValues ++ J3row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkJ4 :
    (J4row.witnessValues ++ J4row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkJ5 :
    (J5row.witnessValues ++ J5row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkJ6 :
    (J6row.witnessValues ++ J6row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkJ7 :
    (J7row.witnessValues ++ J7row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkJ8 :
    (J8row.witnessValues ++ J8row.generatorValues).all (checkV .J) = true := by
  decide +kernel

private theorem checkB0 :
    (B0row.witnessValues ++ B0row.generatorValues).all (checkV .B) = true := by
  decide +kernel

private theorem checkB1 :
    (B1row.witnessValues ++ B1row.generatorValues).all (checkV .B) = true := by
  decide +kernel

private theorem checkB2 :
    (B2row.witnessValues ++ B2row.generatorValues).all (checkV .B) = true := by
  decide +kernel

private theorem checkB3 :
    (B3row.witnessValues ++ B3row.generatorValues).all (checkV .B) = true := by
  decide +kernel

private theorem checkB4 :
    (B4row.witnessValues ++ B4row.generatorValues).all (checkV .B) = true := by
  decide +kernel

private theorem checkB5 :
    (B5row.witnessValues ++ B5row.generatorValues).all (checkV .B) = true := by
  decide +kernel

private theorem checkB6 :
    (B6row.witnessValues ++ B6row.generatorValues).all (checkV .B) = true := by
  decide +kernel

private theorem checkB7 :
    (B7row.witnessValues ++ B7row.generatorValues).all (checkV .B) = true := by
  decide +kernel

private theorem checkB8 :
    (B8row.witnessValues ++ B8row.generatorValues).all (checkV .B) = true := by
  decide +kernel

theorem checks_all : rows.all checkRow = true := by
  simp only [rows,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨checkJ0, checkJ1, checkJ2, checkJ3, checkJ4, checkJ5, checkJ6, checkJ7, checkJ8,
    checkB0, checkB1, checkB2, checkB3, checkB4, checkB5, checkB6, checkB7, checkB8,True.intro⟩

theorem dyadic_realized (c : CheckedRow) (hc : c ∈ rows) :
    Nonempty (Realized c.run c.run.localRows[c.index]) := by
  obtain ⟨hp,_,w,g,l,hm,hpr⟩ := c.sound
  have hside : c.run.side = c.place.side :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp c.projection_checked).1).2.1
  have h := List.all_eq_true.mp checks_all c hc
  simp only [checkRow, List.all_append, Bool.and_eq_true, hside] at h
  apply Coordinates.realized hpr
  let ws := c.run.localRows[c.index].witnesses.map
    (Witness.representativeCoeffs c.run.twist c.run.side.theta)
  change Coordinates c.run.side c.run.localRows[c.index].place ws c.run.generators w g
  rw [hp,hside]
  change (do
    let x ← allMasks c.place ws c.certificate.witnessValues
    let y ← allMasks c.place c.run.generators c.certificate.generatorValues
    let z ← allMasks c.place c.run.labels c.certificate.labelValues
    pure (x,y,z)) = some (w,g,l) at hm
  cases hw : allMasks c.place ws c.certificate.witnessValues <;> simp [hw] at hm
  cases hg : allMasks c.place c.run.generators c.certificate.generatorValues <;> simp [hg] at hm
  cases hl : allMasks c.place c.run.labels c.certificate.labelValues <;> simp [hl] at hm
  obtain ⟨rfl,rfl,rfl⟩ := hm
  exact coordinates_of_bound (decode_zero _) (decode_add _) (decode_inj _)
    (masks_sound hw h.1) (masks_sound hg h.2)

theorem dyadic_rows {r : Run} (hr : r ∈ Archive.allRuns) {row : LocalRow}
    (hw : row ∈ r.localRows) (hp : row.place = 2) : Nonempty (Realized r row) := by
  have h : (r,row) ∈ rowsAt (· == 2) := List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr
    ⟨row,List.mem_filter.mpr ⟨hw,by simp [hp]⟩,rfl⟩⟩
  rw [dyadic_coverage] at h
  obtain ⟨c,hc,he⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact dyadic_realized c hc

#print axioms dyadic_rows

end
end Seven.Descent.Global.Dya
