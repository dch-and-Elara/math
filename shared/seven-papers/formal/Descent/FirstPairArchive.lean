import Descent.FirstPairRows
import Descent.Main

namespace Seven.Descent.FirstPair

open Seven.Mumford Archive OddArchive

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem eval_ints (u : IPoly) :
    QPoly.eval root (u.map (fun c : ℤ => (c : ℚ))) = IPoly.eval root u := by
  induction u with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,IPoly.eval,QPoly.eval,ih,map_intCast]

private theorem column_eq (a : QPoly) (x : K) (u : IPoly)
    (hu : QPoly.scale 2 a = u.map (fun c : ℤ => (c : ℚ)))
    (hv : IPoly.eval root u = 2*x) : QPoly.eval root a = x := by
  apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
  simpa only [QPoly.eval_scale,map_ofNat,eval_ints,hv] using congrArg (QPoly.eval root) hu

def col (i : ℕ) := QPoly.eval root (B5.generators[i]?.getD [])

theorem columns :
    col 0 = -1 ∧ col 1 = -(y : K) ∧ col 12 = (gammaP : K) ∧ col 13 = (mateP : K) ∧
    col 14 = (gammaQ : K) ∧ col 15 = (mateQ : K) := by
  exact ⟨column_eq _ _ [-2,0,0,0] (by decide +kernel) (by decide +kernel),
    column_eq _ _ [1,1,-1,0] (by decide +kernel) (by decide +kernel),
    column_eq _ _ [-68,41,-23,7] (by decide +kernel) (by decide +kernel),
    column_eq _ _ [-43,-16,-2,-7] (by decide +kernel) (by decide +kernel),
    column_eq _ _ [55,60,-6,7] (by decide +kernel) (by decide +kernel),
    column_eq _ _ [116,-69,15,-7] (by decide +kernel) (by decide +kernel)⟩

theorem correction_columns :
    col 0 * col 1 * col 12 = (y : K) * gammaP ∧
    col 0 * col 1 * col 14 = (y : K) * gammaQ := by
  obtain ⟨a,b,c,_,d,_⟩ := columns
  simp [a,b,c,d]

theorem archive_uniformizers :
    QPoly.eval root Bp797.factors[0].uniformizer = (gammaP : K) ∧
    QPoly.eval root Bp797.factors[1].uniformizer = (mateP : K) ∧
    QPoly.eval root Bp1181.factors[0].uniformizer = (gammaQ : K) ∧
    QPoly.eval root Bp1181.factors[1].uniformizer = (mateQ : K) := columns.2.2

theorem archive_factors :
    IPoly.eval (P₀.map z) Bp797.factors[0].factor = 0 ∧
    IPoly.eval (P₁.map z) Bp797.factors[1].factor = 0 ∧
    IPoly.eval (Q₀.map z) Bp1181.factors[0].factor = 0 ∧
    IPoly.eval (Q₁.map z) Bp1181.factors[1].factor = 0 ∧
    IPoly.eval (P₁.map z) Bp797.factors[0].factor ≠ 0 ∧
    IPoly.eval (P₀.map z) Bp797.factors[1].factor ≠ 0 ∧
    IPoly.eval (Q₁.map z) Bp1181.factors[0].factor ≠ 0 ∧
    IPoly.eval (Q₀.map z) Bp1181.factors[1].factor ≠ 0 := by
  rw [P₀_z,P₁_z,Q₀_z,Q₁_z]
  decide +kernel

def rowP := B5.localRows[5]
def rowQ := B5.localRows[6]

theorem witness_points :
    (∀ w ∈ rowP.witnesses, Witness.Point .B 941257 797 (.inr primeP.out) w) ∧
    (∀ w ∈ rowQ.witnesses, Witness.Point .B 941257 1181 (.inr primeQ.out) w) := by
  constructor
  · intro w hw
    exact (check_contains_points B5_checked (List.getElem_mem (l := B5.localRows) (n := 5) _) hw).choose_spec
  · intro w hw
    exact (check_contains_points B5_checked (List.getElem_mem (l := B5.localRows) (n := 6) _) hw).choose_spec

theorem witness_representatives :
    rowP.witnesses.map (Witness.squareclassRepresentative B5.twist theta) = [branch,traceP] ∧
    rowQ.witnesses.map (Witness.squareclassRepresentative B5.twist theta) = [branch,traceQ] := by
  norm_num [rowP,rowQ,B5,Witness.squareclassRepresentative,branch,traceP,traceQ]

/-- Select columns 0,1 (their product is y) and one of 12 or 14. -/
def correctionSelection (q : Bool) :=
  [true,true] ++ List.replicate 10 false ++ [!q,false,q,false]

def oldRows := B5.localRows.take 5

theorem old_places : oldRows.map LocalRow.place = [0,2,3,11,71] ∧
    B5.localRows = oldRows ++ [rowP,rowQ] := ⟨rfl,rfl⟩

theorem old_tests (row : LocalRow) (h : row ∈ oldRows) (q : Bool) :
    evalList row.quotient (correctionSelection q) = 0 := by
  have ht : oldRows.all (fun r => evalList r.quotient (correctionSelection q) == 0) = true := by
    cases q <;> decide +kernel
  exact eq_of_beq (List.all_eq_true.mp ht row h)

/-- The unique matching witness-span entry for each old correction, with the
    same arithmetic masks and quotient coordinates as the archived descent. -/
theorem old_corrections (row : LocalRow) (h : row ∈ oldRows) :
    ∃ w g l, MaskSource B5 row w g l ∧ Projected row w g l ∧
      ∀ q : Bool, (spanOf w).count (evalList g (correctionSelection q)) = 1 := by
  have hr : B5 ∈ allRuns := List.getElem_mem (l := allRuns) (n := 14) (by decide)
  have hrow : row ∈ B5.localRows := old_places.2.symm ▸ List.mem_append_left _ h
  obtain ⟨w,g,l,hs,hp⟩ := archived_projections hr hrow
  refine ⟨w,g,l,hs,hp,fun q => ?_⟩
  exact List.count_eq_one_of_mem (spanLaw w).nodup ((hp.selection _).mp (old_tests row h q))

end
end Seven.Descent.FirstPair
