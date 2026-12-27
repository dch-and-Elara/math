import Descent.GlobalSelmer
namespace Seven.Tower.Detection
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive Seven.Tower.LocalGlobal
noncomputable section

abbrev E := K .J
def h : E := 2 - (root .J)^2
theorem h_ne : h ≠ 0 := by decide +kernel

def Column (r : Run) (t : K r.side) : Prop :=
  ∃ b : Fin r.columns.length → Bool, evalColumns r.columns b = 0 ∧
    pick (classes r) (List.ofFn b) = cl t

/-- Geometry of the rational descent, in the quartic coordinate of the
kernel of the norm. The finite archive's fibres are used only on its
support. At other good primes the unramified test is on cohomology itself. -/
structure LocalData {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ v, AddCommGroup (L v)]
    (loc : ∀ v, G →+ L v) (δ : H →+ G) (r : Run) where
  rootKernel : H ≃ RootKernel r.side
  kummer : (p : ℕ) → Subgroup (Fibre r.side p)
  compare : ∀ v : PlaceQ, v.val = 0 ∨ v.val ∈ support → ∀ x : H,
    localize r.side v.val (rootKernel x).val.2 ∈ kummer v.val → loc v (δ x) = 0
  good : ∀ p : ℕ, ∀ hp : p.Prime, ¬p ∣ 2*3*11*71*r.twist.natAbs →
    ∀ x : H, Unramified p (rootKernel x).val.2 → loc ⟨p,.inr hp⟩ (δ x) = 0
  point : ∀ (p : ℕ) (hp : p = 0 ∨ p.Prime), p = 0 ∨ p ∈ support → ∀ w : Witness,
    w.check r.side r.twist p = true → Witness.Point r.side r.twist p hp w →
    w.squareclassRepresentative r.twist (theta r.side) ≠ 0 →
    localize r.side p (witnessClass r w) ∈ kummer p

section
variable {r : Run} {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ v, AddCommGroup (L v)] {loc : ∀ v, G →+ L v} {δ : H →+ G}

def coordinate (D : LocalData loc δ r) := D.rootKernel.trans (project r.side)

theorem listed (hr : r ∈ allRuns) {row : LocalRow} (hw : row ∈ r.localRows) :
    row.place = 0 ∨ row.place ∈ support :=
  ((place_rows hr row.place).mp ⟨row,hw,rfl⟩).imp_right ((valid_run hr).1.subset _)

theorem witness_mem (hr : r ∈ allRuns) (D : LocalData loc δ r)
    {row : LocalRow} (hw : row ∈ r.localRows) :
    ∀ x ∈ imageOf r row, x ∈ D.kummer row.place := by
  intro x hx
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp hx
  have hc := List.all_eq_true.mp allRuns_checked r hr
  obtain ⟨hp,ht⟩ := check_contains_points hc hw h
  have hrow := List.all_eq_true.mp hc row hw
  have hpw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrow).2).1
  exact D.point _ hp (listed hr hw) w (List.all_eq_true.mp hpw w h) ht (witness_nonzero hr hw h)

theorem local_to_selmer (hr : r ∈ allRuns) (D : LocalData loc δ r) (x : H)
    (hs : Supported (placesOf r) (coordinate D x))
    (ht : ∀ row ∈ r.localRows, localize r.side row.place (coordinate D x) ∈ D.kummer row.place) :
    x ∈ selmer loc δ := by
  rw [selmer_iff]
  rintro ⟨p,hp⟩
  by_cases h : p = 0 ∨ p ∈ placesOf r
  · apply D.compare _ (h.imp_right ((valid_run hr).1.subset _))
    change localize r.side p (coordinate D x) ∈ D.kummer p
    obtain ⟨row,hrw,rfl⟩ := (place_rows hr p).mpr h
    exact ht _ hrw
  · have hq := hp.resolve_left (fun he => h (.inl he))
    have ho : p ∉ placesOf r := fun he => h (.inr he)
    exact D.good p hq (mt (support_iff hr p hq).mpr ho) x
      ((good_tests (valid_run hr).1 _).mp hs p hq ho)

theorem span_mem (hr : r ∈ allRuns) (D : LocalData loc δ r)
    {row : LocalRow} (hw : row ∈ r.localRows) (d : Realized r row)
    (b : List Bool) (hb : evalList row.quotient b = 0) :
    localize r.side row.place (pick (classes r) b) ∈ D.kummer row.place := by
  rw [pick_map,← columnsAt,d.cols,decode_pick _ d.zero d.add]
  apply contained_span _ d.decode d.zero d.add d.w _ _ ((d.projected.selection b).mp hb)
  intro x hx
  apply witness_mem hr D hw
  rw [d.witness]
  exact List.mem_map.mpr ⟨x,hx,rfl⟩

end

def col1 (i : Fin 12) : E := (input J1)[i]
def col2 (i : Fin 13) : E := (input J2)[i]
def col3 (i : Fin 14) : E := (input J3)[i]

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem J1_79 : Column J1 79 := by
  refine ⟨fun i => decide (i.val = 11),by decide +kernel,?_⟩
  change ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * (cl (L:=E) ((col1 11)) * (1)))))))))))) : Sq E) = cl (L:=E) 79
  simp only [one_mul,mul_one]
  exact congrArg (cl (L:=E)) (by decide +kernel : (col1 11) = (79 : E))

theorem J1_h : Column J1 h := by
  refine ⟨fun i => decide (i.val = 0 ∨ i.val = 3),by decide +kernel,?_⟩
  change (cl (L:=E) ((col1 0)) * ((1 : Sq E) * ((1 : Sq E) * (cl (L:=E) ((col1 3)) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * (1)))))))))))) : Sq E) = cl (L:=E) h
  simp only [one_mul,mul_one]
  have h0 : (col1 0) ≠ 0 := by decide +kernel
  have h3 : (col1 3) ≠ 0 := by decide +kernel
  rw [← cl_mul (L:=E) h0 h3]
  exact congrArg (cl (L:=E)) (by decide +kernel : (col1 0) * (col1 3) = h)

theorem J2_19 : Column J2 19 := by
  refine ⟨fun i => decide (i.val = 8),by decide +kernel,?_⟩
  change ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * (cl (L:=E) ((col2 8)) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * (1))))))))))))) : Sq E) = cl (L:=E) 19
  simp only [one_mul,mul_one]
  exact congrArg (cl (L:=E)) (by decide +kernel : (col2 8) = (19 : E))

theorem J2_h : Column J2 h := by
  refine ⟨fun i => decide (i.val = 0 ∨ i.val = 3),by decide +kernel,?_⟩
  change (cl (L:=E) ((col2 0)) * ((1 : Sq E) * ((1 : Sq E) * (cl (L:=E) ((col2 3)) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * (1))))))))))))) : Sq E) = cl (L:=E) h
  simp only [one_mul,mul_one]
  have h0 : (col2 0) ≠ 0 := by decide +kernel
  have h3 : (col2 3) ≠ 0 := by decide +kernel
  rw [← cl_mul (L:=E) h0 h3]
  exact congrArg (cl (L:=E)) (by decide +kernel : (col2 0) * (col2 3) = h)

theorem J3_19 : Column J3 19 := by
  refine ⟨fun i => decide (i.val = 8),by decide +kernel,?_⟩
  change ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * (cl (L:=E) ((col3 8)) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * (1)))))))))))))) : Sq E) = cl (L:=E) 19
  simp only [one_mul,mul_one]
  exact congrArg (cl (L:=E)) (by decide +kernel : (col3 8) = (19 : E))

theorem J3_79 : Column J3 79 := by
  refine ⟨fun i => decide (i.val = 12),by decide +kernel,?_⟩
  change ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * ((1 : Sq E) * (cl (L:=E) ((col3 12)) * ((1 : Sq E) * (1)))))))))))))) : Sq E) = cl (L:=E) 79
  simp only [one_mul,mul_one]
  exact congrArg (cl (L:=E)) (by decide +kernel : (col3 12) = (79 : E))

end
#print axioms local_to_selmer
#print axioms span_mem
#print axioms J1_h
#print axioms J3_79
end Seven.Tower.Detection