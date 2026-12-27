import Tower.NormArchive
import Descent.GlobalSelmer

namespace Seven.Tower.Norm
open Seven.Descent Seven.Descent.Archive
open Seven.Descent.Global (atPlace dimension)
noncomputable section

/-- The explicit descent evaluation on a single divisor. The point is
given by an ordinate in the scalar or quadratic local algebra. -/
def Evaluates {A : Type} [AddCommGroup A] {p : ℕ} (r : Run)
    (k : A →+ Squareclasses r.side p) : Prop :=
  ∀ (w : Witness) (hp : p = 0 ∨ p.Prime), Witness.Point r.side r.twist p hp w →
    Global.Witness.avoidsZero w → w.squareclassRepresentative r.twist (Global.theta r.side) ≠ 0 →
    Seven.Descent.Witness.check r.side r.twist p w = true →
    Additive.ofMul (atPlace r.side p (w.representativeCoeffs r.twist r.side.theta)) ∈ k.range

/-- The abscissas have been verified by the archive, independently of
the local doubling index and the squareclass coordinate calculation. -/
theorem ArchiveValues.rowPoints {A : Type} [AddCommGroup A] {r : Run} {row : LocalRow}
    (hr : r ∈ allRuns) (hw : row ∈ r.localRows) {p : ℕ} (hp : row.place = p)
    {d : Decoder (Squareclasses r.side p)} {ms : List ℕ}
    (v : ArchiveValues r row.witnesses d ms) (k : A →+ Squareclasses r.side p)
    (evaluate : Evaluates r k) (index : (twice A).range.index = 2^dimension r.side p)
    (count : (spanOf ms).length = 2^row.dimension) : RowPoints d k ms := by
  refine ⟨v.width,?_,by rw [index]; positivity,?_⟩
  · intro m hm
    have h : d.read m ∈ ms.map d.read := List.mem_map.mpr ⟨m,hm,rfl⟩
    rw [← v.values] at h
    obtain ⟨w,hm',e⟩ := List.mem_map.mp h
    rw [← e]
    subst p
    have hc := List.all_eq_true.mp allRuns_checked r hr
    obtain ⟨h,pt⟩ := check_contains_points hc hw hm'
    have checked : Seven.Descent.Witness.check r.side r.twist row.place w = true := by
      have rowChecked := List.all_eq_true.mp hc row hw
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rowChecked).2).1 w hm'
    exact evaluate w h pt (Global.witness_avoids_zero hr hw hm') (Global.witness_nonzero hr hw hm') checked
  rw [index,count,Global.rows_dim hr hw,hp]

/-- The good unramified Kummer image is the even-valuation line for an
inert quartic. Here the decoder's unit class is shown to occur using
injectivity modulo doubling and the unramified containment theorem. -/
theorem inert_rowPoints {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (d : Decoder C) (width : d.width = 2) (k : A →+ C)
    (evenVal : ∀ a, k a = 0 ∨ k a = d.read 2)
    (kernel : k.ker = (twice A).range) (index : (twice A).range.index = 2) :
    RowPoints d k inert := by
  have h : ∃ a, k a ≠ 0 := by
    by_contra! e
    have he : k.ker = ⊤ := by ext a; simp [e]
    rw [← kernel,he,AddSubgroup.index_top] at index
    omega
  obtain ⟨a,ha⟩ := h
  refine ⟨?_,?_,by rw [index]; decide,by rw [index]; decide⟩
  · intro n hn
    have e : n = 2 := List.mem_singleton.mp hn
    rw [e,width]
    decide
  · intro n hn
    obtain rfl := List.mem_singleton.mp hn
    exact ⟨a,(evenVal a).resolve_left ha⟩

/-- Two certified witness lists on the same quartic algebra suffice.
The two index inputs are the local doubling indices of the two Jacobians. -/
theorem Local.tested_archive (L : Local) (E : Geometric L.q) {r t : Run}
    (same : t.side = r.side) {lrow rrow : LocalRow} {p : ℕ}
    (hr : r ∈ allRuns) (ht : t ∈ allRuns) (hl : lrow ∈ r.localRows) (hh : rrow ∈ t.localRows)
    (pl : lrow.place = p) (pr : rrow.place = p)
    {d : Decoder (Squareclasses r.side p)} {ms ns : List ℕ}
    (left : ArchiveValues r lrow.witnesses d ms)
    (right : ArchiveValues t rrow.witnesses (same.symm ▸ d) ns)
    (k : L.A →+ Squareclasses r.side p) (l : L.B →+ Squareclasses r.side p)
    (compare : ∀ x y, k x = l y ↔ E.coincide x y)
    (evalL : Evaluates r k) (evalR : Evaluates t (same.symm ▸ l))
    (indexL : (twice L.A).range.index = 2^dimension r.side p)
    (indexR : (twice L.B).range.index = 2^dimension t.side p)
    (countL : (spanOf ms).length = 2^lrow.dimension)
    (countR : (spanOf ns).length = 2^rrow.dimension) : L.Tested ⟨ms,ns⟩ := by
  cases t with
  | mk a twist generators labels rows nullity =>
    change a = r.side at same
    subst a
    exact L.tested_of_coordinates _ E d (squareclasses_two _ _) _ _ compare
      (left.rowPoints hr hl pl k evalL indexL countL)
      (right.rowPoints ht hh pr l evalR indexR countR)

end
#print axioms ArchiveValues.rowPoints
#print axioms inert_rowPoints
#print axioms Local.tested_archive
end Seven.Tower.Norm
