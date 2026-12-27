import Tower.NormSeedRows

namespace Seven.Tower.Norm
open Seven.Descent Seven.Descent.Archive
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- One side of a local comparison. An archived row carries its actual
run and members. The inert case uses an unramified Kummer class. -/
inductive SeedRow (p : ℕ) : (a : Side) → Decoder (Squareclasses a p) → List ℕ → Type
  | archived (r : Run) (row : LocalRow) (m : List ℕ) (d : Decoder (Squareclasses r.side p))
      (hr : r ∈ allRuns) (hw : row ∈ r.localRows) (place : row.place = p)
      (values : ArchiveValues r row.witnesses d m)
      (count : (spanOf m).length = 2^row.dimension) : SeedRow p r.side d m
  | unramified {a : Side} {d : Decoder (Squareclasses a p)}
      (width : d.width = 2) : SeedRow p a d inert

namespace SeedRow

variable {p : ℕ} {A : Type} [AddCommGroup A]

def Geometry : {a : Side} → {d : Decoder (Squareclasses a p)} → {m : List ℕ} →
    SeedRow p a d m → (A →+ Squareclasses a p) → Prop
  | _, _, _, .archived r _ _ _ _ _ _ _ _, k =>
    Evaluates r k ∧ (twice A).range.index = 2^Global.dimension r.side p
  | _, d, _, .unramified _, k => (∀ x, k x = 0 ∨ k x = d.read 2) ∧
    k.ker = (twice A).range ∧ (twice A).range.index = 2

theorem points {a : Side} {d : Decoder (Squareclasses a p)} {m : List ℕ}
    (R : SeedRow p a d m) (k : A →+ Squareclasses a p) (h : R.Geometry k) : RowPoints d k m := by
  cases R with
  | archived r row m d hr hw place values count =>
    exact values.rowPoints hr hw place k h.1 h.2 count
  | unramified width => exact inert_rowPoints d width k h.1 h.2.1 h.2.2

end SeedRow

structure SeedPair (p : ℕ) (r : Row) where
  decoder : Decoder (Squareclasses .J p)
  left : SeedRow p .J decoder r.left
  right : SeedRow p .J decoder r.right

/-- The geometric Kummer comparison uses equality in cohomology, tested
on chosen halves modulo coboundaries from geometric two-torsion. -/
structure SeedKummer {p : ℕ} (L : Local) where
  geometry : Geometric L.q
  k : L.A →+ Squareclasses .J p
  l : L.B →+ Squareclasses .J p
  a : L.A → geometry.V
  b : L.B → geometry.V
  ha : ∀ x, a x + a x = geometry.ι (L.q.i x)
  hb : ∀ y, b y + b y = geometry.ι (L.q.j y)
  classes : ∀ x y, k x = l y ↔ ∃ t : geometry.V, t+t = 0 ∧ ∀ g,
    geometry.ordinary (a x) g = geometry.signed (b y) g + geometry.ordinary t g

theorem SeedPair.tested {p : ℕ} {r : Row} (H : SeedPair p r) (L : Local) (E : Geometric L.q)
    (k : L.A →+ Squareclasses .J p) (l : L.B →+ Squareclasses .J p)
    (compare : ∀ x y, k x = l y ↔ E.coincide x y)
    (left : H.left.Geometry k) (right : H.right.Geometry l) : L.Tested r :=
  L.tested_of_coordinates r E H.decoder (squareclasses_two _ _) k l compare
    (H.left.points k left) (H.right.points l right)

theorem SeedPair.tested_kummer {p : ℕ} {r : Row} (H : SeedPair p r) (L : Local)
    (K : SeedKummer (p := p) L) (left : H.left.Geometry K.k) (right : H.right.Geometry K.l) :
    L.Tested r :=
  H.tested L K.geometry K.k K.l (fun x y => (K.classes x y).trans
    (K.geometry.coincide_of_halves x y _ _ (K.ha x) (K.hb y)).symm) left right

private def realSeed (r : Run) {xs : List ℝ} (h : RealFrame r.side xs)
    (hr : r ∈ allRuns) (hm : r.realRow ∈ r.localRows) (hp : r.realRow.place = 0)
    (check : ∀ w ∈ r.realRow.witnesses, (checkedMask r.side.boxes
      (w.representativeCoeffs r.twist r.side.theta)).isSome)
    (count : (spanOf (real r)).length = 2^r.realRow.dimension) :
    SeedRow 0 r.side (realDecoder h) (real r) :=
  .archived _ _ _ _ hr hm hp (real_values_checked h check) count

private def dyaSeed (c : DyadicArchive.CheckedRow)
    (hc : c ∈ DyadicArchive.rows) (hr : c.run ∈ allRuns) (hp : c.run.localRows[c.index].place = 2)
    (count : (spanOf (dyadic c.certificate)).length = 2^c.run.localRows[c.index].dimension) :
    SeedRow 2 c.run.side (dyadicDecoder c.run.side) (dyadic c.certificate) :=
  .archived _ _ _ _ hr (List.getElem_mem _) hp (dyadic_values_checked c hc) count

def oddSeed (c : OddArchive.CheckedRow)
    {p : ℕ} {fs : List OddFactor} (same : c.place = ⟨c.run.side,p+1,fs⟩)
    (d : Global.OddFrame c.run.side (p+1) fs)
    (hc : c ∈ OddArchive.rows) (hr : c.run ∈ allRuns)
    (count : (spanOf (odd c)).length = 2^c.run.localRows[c.index].dimension) :
    SeedRow (p+1) c.run.side (oddDecoder d) (odd c) := by
  have hp : c.run.localRows[c.index].place = p+1 := c.sound.1.symm.trans
    (congrArg OddPlace.prime same)
  exact .archived _ _ _ _ hr (List.getElem_mem _) hp (odd_values_checked c hc same d) count

open OddArchive

private def oddFrameJ (p : ℕ) (fs : List OddFactor)
    (h : Global.factorsOK .J (p+1) fs = true) := Global.oddFrameOf h

macro "seed_archive" : tactic => `(tactic|
  first
  | rfl
  | exact List.getElem_mem (i := 0) _
  | exact List.mem_cons_self ..
  | (simp only [allRuns, DyadicArchive.rows, OddArchive.rows, List.mem_cons,
      eq_self, true_or, or_true]; done)
  | decide +kernel)

set_option maxRecDepth 8192 in
def firstReal (b : Bool) : SeedPair 0 (aRow b 0) := by
  let xs := (real_frames_exist .J).choose
  let h := (real_frames_exist .J).choose_spec
  cases b
  · exact ⟨realDecoder h,realSeed J0 h (by seed_archive) (by seed_archive) rfl
      (by decide +kernel) (by decide +kernel),realSeed J1 h (by seed_archive)
      (by seed_archive) rfl (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨realDecoder h,realSeed J2 h (by seed_archive) (by seed_archive) rfl
      (by decide +kernel) (by decide +kernel),realSeed J3 h (by seed_archive)
      (by seed_archive) rfl (by decide +kernel) (by decide +kernel)⟩

private def dya0 := DyadicArchive.rows[0]
private def dya1 := DyadicArchive.rows[1]
private def dya2 := DyadicArchive.rows[2]
private def dya3 := DyadicArchive.rows[3]

macro "seed_dya" : tactic => `(tactic|
  first
  | exact List.getElem_mem _
  | (simp only [dya0, dya1, dya2, dya3, DyadicArchive.rows, List.getElem_cons_zero,
      List.getElem_cons_succ, allRuns, List.mem_cons, eq_self, true_or, or_true]; done)
  | decide +kernel)

def firstDyadic (b : Bool) : SeedPair 2 (aRow b 1) := by
  cases b
  · exact ⟨dyadicDecoder .J,dyaSeed dya0 (by seed_dya) (by seed_dya) rfl (by decide +kernel),
      dyaSeed dya1 (by seed_dya) (by seed_dya) rfl (by decide +kernel)⟩
  · exact ⟨dyadicDecoder .J,dyaSeed dya2 (by seed_dya) (by seed_dya) rfl (by decide +kernel),
      dyaSeed dya3 (by seed_dya) (by seed_dya) rfl (by decide +kernel)⟩

def secondDyadic : SeedPair 2 (bRow 1) :=
  ⟨dyadicDecoder .J,dyaSeed dya0 (by seed_dya) (by seed_dya) rfl (by decide +kernel),
    dyaSeed dya2 (by seed_dya) (by seed_dya) rfl (by decide +kernel)⟩

macro "seed_odd " c:ident " at " d:term : term =>
  `(Seven.Tower.Norm.oddSeed $c rfl $d (by seed_archive)
    (by unfold $c; simp only [allRuns,List.mem_cons,eq_self,true_or,or_true]) (by decide +kernel))

private def frame3 := oddFrameJ 2 Jp3.factors (by decide +kernel)
private def frame11 := oddFrameJ 10 Jp11.factors (by decide +kernel)
private def frame71 := oddFrameJ 70 Jp71.factors (by decide +kernel)
private def frame79 := oddFrameJ 78 Jp79.factors (by decide +kernel)
private def frame19 := oddFrameJ 18 Jp19.factors (by decide +kernel)
private def frame85121 := oddFrameJ 85120 Jp85121.factors (by decide +kernel)

def firstAt3 (b : Bool) : SeedPair 3 (aRow b 2) := by
  cases b
  · exact ⟨oddDecoder frame3,seed_odd J0_2 at frame3,seed_odd J1_2 at frame3⟩
  · exact ⟨oddDecoder frame3,seed_odd J2_2 at frame3,seed_odd J3_2 at frame3⟩

def firstAt11 (b : Bool) : SeedPair 11 (aRow b 3) := by
  cases b
  · exact ⟨oddDecoder frame11,seed_odd J0_3 at frame11,seed_odd J1_3 at frame11⟩
  · exact ⟨oddDecoder frame11,seed_odd J2_3 at frame11,seed_odd J3_3 at frame11⟩

def firstAt71 (b : Bool) : SeedPair 71 (aRow b 4) := by
  cases b
  · exact ⟨oddDecoder frame71,seed_odd J0_4 at frame71,seed_odd J1_4 at frame71⟩
  · exact ⟨oddDecoder frame71,seed_odd J2_5 at frame71,seed_odd J3_5 at frame71⟩

def firstAt79 (b : Bool) : SeedPair 79 (aRow b 5) := by
  cases b
  · exact ⟨oddDecoder frame79,.unramified rfl,seed_odd J1_5 at frame79⟩
  · exact ⟨oddDecoder frame79,.unramified rfl,seed_odd J3_6 at frame79⟩

def secondAt11 : SeedPair 11 (bRow 2) :=
  ⟨oddDecoder frame11,seed_odd J0_3 at frame11,seed_odd J2_3 at frame11⟩

def secondAt19 : SeedPair 19 (bRam false) :=
  ⟨oddDecoder frame19,.unramified rfl,seed_odd J2_4 at frame19⟩

def secondAt85121 : SeedPair 85121 (bRam true) :=
  ⟨oddDecoder frame85121,.unramified rfl,seed_odd J2_6 at frame85121⟩

end
#print axioms SeedPair.tested
#print axioms firstReal
#print axioms firstAt79
#print axioms secondDyadic
#print axioms secondAt85121
end Seven.Tower.Norm
