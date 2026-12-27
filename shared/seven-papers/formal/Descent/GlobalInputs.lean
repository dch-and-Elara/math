import Descent.GlobalSupport

namespace Seven.Descent.Global

open NumberField Archive Seven.Mumford
noncomputable section

def placesOf (r : Run) := (r.localRows.map LocalRow.place).filter (· != 0)

def input (r : Run) := r.generators.map (QPoly.eval (root r.side))

def integralCols (a : Side) (ps : List ℕ) :=
  (generators a ps).map (fun x : O a => (x : K a))

def dataTest (r : Run) : Bool :=
  let ps := placesOf r
  decide (ps.Nodup ∧ ps.prod = 2*3*11*71*r.twist.natAbs ∧
    (r.localRows.map LocalRow.place) = 0::ps ∧ r.twist ≠ 0 ∧
    r.generators.length = (generators r.side ps).length) &&
    ps.all (fun p => decide (p ∈ support))

theorem input_places : allRuns.all dataTest = true := by decide +kernel

theorem valid_run {r : Run} (hr : r ∈ allRuns) : Valid (placesOf r) ∧
    (placesOf r).prod = 2*3*11*71*r.twist.natAbs ∧
    r.localRows.map LocalRow.place = 0::placesOf r ∧ r.twist ≠ 0 ∧
    r.generators.length = (generators r.side (placesOf r)).length := by
  have h := List.all_eq_true.mp input_places r hr
  unfold dataTest at h
  obtain ⟨hc,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn,ht⟩ := of_decide_eq_true hc
  exact ⟨⟨fun p h => of_decide_eq_true (List.all_eq_true.mp hp p h),hn⟩,ht⟩

theorem support_iff {r : Run} (hr : r ∈ allRuns) (p : ℕ) (hp : p.Prime) :
    p ∈ placesOf r ↔ p ∣ 2*3*11*71*r.twist.natAbs := by
  obtain ⟨hs,hval,hrest⟩ := valid_run hr
  rw [← hval]
  generalize placesOf r = ps at *
  clear hval hrest
  induction ps with
  | nil => simp [hp.not_dvd_one]
  | cons q ps ih =>
    have hq := rational_prime (hs.subset q (by simp))
    have ht : Valid ps := ⟨fun t h => hs.subset t (by simp [h]),(List.nodup_cons.mp hs.nodup).2⟩
    rw [List.mem_cons,List.prod_cons,hp.dvd_mul,ih ht,Nat.dvd_prime hq,or_iff_right hp.ne_one]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem input_eq {r : Run} (hr : r ∈ allRuns) :
    input r = integralCols r.side (placesOf r) := by
  simp only [allRuns,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

end
end Seven.Descent.Global
