import Descent.GlobalOddMasks
import Descent.GlobalOddArchive

namespace Seven.Descent.Global

open Seven.Mumford
noncomputable section

variable {a : Side} {p : ℕ} {fs : List OddFactor}

theorem extend_bound {k : ℕ} {vs s : List ℕ}
    (hv : ∀ v ∈ vs, v < 2^k) (hs : ∀ x ∈ s, x < 2^k) :
    ∀ x ∈ vs.foldl extendSpan s, x < 2^k := by
  induction vs generalizing s with
  | nil => exact hs
  | cons v vs ih =>
    obtain ⟨h,hv⟩ := List.forall_mem_cons.mp hv
    apply ih hv
    unfold extendSpan
    split
    · exact hs
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hs _ hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Nat.xor_lt_two_pow h (hs _ hy)

def Coordinates (a : Side) (p : ℕ) (ws gs : List QPoly) (w g : List ℕ) : Prop :=
  ∃ D : ℕ → Fibre a p, D 0 = 1 ∧ (∀ x y, D (x ^^^ y) = D x * D y) ∧
    Set.InjOn D {x | x ∈ g.foldl extendSpan (spanOf w)} ∧
    ws.map (atPlace a p) = w.map D ∧ gs.map (atPlace a p) = g.map D

theorem coordinates_of_bound {ws gs : List QPoly} {w g : List ℕ} {k : ℕ}
    {D : ℕ → Fibre a p} (h0 : D 0 = 1) (ha : ∀ x y, D (x ^^^ y) = D x * D y)
    (hi : Set.InjOn D {x | x < 2^k})
    (hw : (∀ x ∈ w, x < 2^k) ∧ ws.map (atPlace a p) = w.map D)
    (hg : (∀ x ∈ g, x < 2^k) ∧ gs.map (atPlace a p) = g.map D) :
    Coordinates a p ws gs w g :=
  ⟨D,h0,ha,hi.mono (fun x hx => extend_bound hg.1 (extend_bound hw.1
    (s := [0]) (by simp)) x hx),hw.2,hg.2⟩

theorem Coordinates.realized {r : Run} {row : LocalRow} {w g l : List ℕ}
    (hp : Projected row w g l) (hc : Coordinates r.side row.place
      (row.witnesses.map (Witness.representativeCoeffs r.twist r.side.theta))
      r.generators w g) : Nonempty (Realized r row) := by
  obtain ⟨D,h0,ha,hi,hw,hg⟩ := hc
  exact ⟨⟨w,g,l,hp,D,h0,ha,hi,(witness_coeffs r row).trans hw,(columns_coeffs r row).trans hg⟩⟩

theorem odd_coordinates {v : OddPlace} {ws gs : List QPoly} {w g : List ℕ}
    {ts us : List (List OddValue)}
    (hv : factorsOK v.side v.prime v.factors = true) (hp : 2 < v.prime)
    (cw : checks v.side v.prime v.factors ws ts = true)
    (cg : checks v.side v.prime v.factors gs us = true)
    (hw : oddMasks v ws ts = some w) (hg : oddMasks v gs us = some g) :
    Coordinates v.side v.prime ws gs w g := by
  obtain ⟨a,p,fs⟩ := v
  cases p with
  | zero => exact absurd hp (show ¬2 < (0:ℕ) by decide)
  | succ p =>
    let d : OddFrame a (p+1) fs := oddFrameOf hv
    exact coordinates_of_bound d.zero d.add d.inj (d.masks ws ts w cw hw) (d.masks gs us g cg hg)

open OddArchive
theorem odd_realized_of {c : CheckedRow} (ha : extraRow c = true)
    (hv : factorsOK c.place.side c.place.prime c.place.factors = true)
    (hp : 2 < c.place.prime) : Nonempty (Realized c.run c.run.localRows[c.index]) := by
  obtain ⟨he,_,w,g,l,hm,hpr⟩ := c.sound
  simp only [extraRow,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hs,cw⟩,cg⟩ := ha
  rw [hs] at cg
  conv at cw => lhs; arg 1; rw [hs]
  apply Coordinates.realized hpr
  let ws := c.run.localRows[c.index].witnesses.map
    (Witness.representativeCoeffs c.run.twist c.run.side.theta)
  change Coordinates c.run.side c.run.localRows[c.index].place ws c.run.generators w g
  suffices hh : Coordinates c.place.side c.place.prime ws c.run.generators w g by
    rw [← he]; exact hs.symm ▸ hh
  change checks _ _ _ ws _ = true at cw
  unfold OddRow.masks at hm
  change (do
    let x ← oddMasks c.place ws c.certificate.witnesses
    let y ← oddMasks c.place c.run.generators c.certificate.generators
    let z ← oddMasks c.place c.run.labels c.certificate.labels
    pure (x,y,z)) = some (w,g,l) at hm
  cases hw : oddMasks c.place ws c.certificate.witnesses <;> simp [hw] at hm
  cases hg : oddMasks c.place c.run.generators c.certificate.generators <;> simp [hg] at hm
  cases hl : oddMasks c.place c.run.labels c.certificate.labels <;> simp [hl] at hm
  obtain ⟨rfl,rfl,rfl⟩ := hm
  exact odd_coordinates hv hp cw cg hw hg

theorem odd_realized (c : CheckedRow) (hc : c ∈ rows) :
    Nonempty (Realized c.run c.run.localRows[c.index]) :=
  odd_realized_of (List.all_eq_true.mp extra_verified c hc)
    (List.all_eq_true.mp factors_verified _ (covered c hc))
    (of_decide_eq_true (List.all_eq_true.mp odd_coverage_places c hc)).2

theorem odd_rows {r : Run} (hr : r ∈ Archive.allRuns) {row : LocalRow}
    (hrow : row ∈ r.localRows) (h0 : row.place ≠ 0) (h2 : row.place ≠ 2) :
    Nonempty (Realized r row) := by
  have h : (r,row) ∈ rowsAt (fun p => p != 0 && p != 2) :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr
      ⟨row,List.mem_filter.mpr ⟨hrow,by simp [h0,h2]⟩,rfl⟩⟩
  rw [odd_coverage] at h
  obtain ⟨c,hc,he⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact odd_realized c hc

#print axioms odd_rows

end
end Seven.Descent.Global
