import Descent.GlobalOutside
import Descent.GlobalCurve
import Descent.GlobalTwoRows
import Tower.PointIndex

namespace Seven.Descent.Global

open Seven.Tower Seven.Tower.LocalGlobal Archive
noncomputable section

abbrev PlaceQ := {p : ℕ // p = 0 ∨ p.Prime}

def dimension (a : Side) (p : ℕ) :=
  if p = 0 then a.boxes.length / 2 else (above a p).length + if p = 2 then 2 else 0

def rowsCheck (r : Run) := r.localRows.all fun row =>
  decide (row.dimension = dimension r.side row.place)

theorem row_dimensions : allRuns.all rowsCheck = true := by decide +kernel

theorem rows_dim {r : Run} (hr : r ∈ allRuns) {row : LocalRow} (hw : row ∈ r.localRows) :
    row.dimension = dimension r.side row.place :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp row_dimensions r hr) row hw)

theorem position {r : Run} (hr : r ∈ allRuns) {row : LocalRow} (hw : row ∈ r.localRows) :
    row.place = 0 ∨ row.place.Prime := by
  have hm := List.mem_map.mpr (show ∃ c ∈ r.localRows, c.place = row.place from ⟨_,hw,rfl⟩)
  rw [(valid_run hr).2.2.1,List.mem_cons] at hm
  exact hm.imp_right (fun h => rational_prime ((valid_run hr).1.subset _ h))

theorem place_rows {r : Run} (hr : r ∈ allRuns) (p : ℕ) :
    (∃ row ∈ r.localRows, row.place = p) ↔ p = 0 ∨ p ∈ placesOf r := by
  rw [← List.mem_map,(valid_run hr).2.2.1,List.mem_cons]

theorem listed_place {r : Run} (hr : r ∈ allRuns) {row : LocalRow} (hw : row ∈ r.localRows) :
    row.place = 0 ∨ row.place ∈ support :=
  ((place_rows hr row.place).mp ⟨row,hw,rfl⟩).imp_right ((valid_run hr).1.subset _)

theorem ofFn_cast {m n : ℕ} (e : m = n) (f : Fin m → Bool) :
    List.ofFn ((Equiv.arrowCongr (finCongr e) (Equiv.refl Bool)) f) = List.ofFn f := by
  subst n
  rfl

theorem basis_pick {r : Run} (hr : r ∈ allRuns) (b : Fin r.columns.length → Bool) :
    (globalBasis hr b).val = pick (classes r) (List.ofFn b) := by
  change word (classes r) ((Equiv.arrowCongr (finCongr (column_length r)) (Equiv.refl Bool)) b) = _
  rw [word_pick,ofFn_cast]

abbrev RootKernel (a : Side) :=
  {w : Sq ℚ × Sq (K a) // w.1 * normMap a w.2 = 1}

section
variable {r : Run} {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ v, AddCommGroup (L v)]
    (loc : ∀ v, G →+ L v) (δ : H →+ G)

/-- The explicit descent and its local Kummer conditions. The indexed fibres
are used at infinity and on the verified prime support. Away from it the
test is the unramified condition on the global class, by Stoll Prop. 4.6. -/
structure DescentMaps (r : Run) where
  rootKernel : H ≃ RootKernel r.side
  kummer : (p : ℕ) → Subgroup (Fibre r.side p)
  finite : ∀ v : PlaceQ, v.val = 0 ∨ v.val ∈ support → Finite (kummer v.val)
  bound : ∀ v : PlaceQ, v.val = 0 ∨ v.val ∈ support →
    Nat.card (kummer v.val) ≤ 2^dimension r.side v.val
  compare : ∀ v : PlaceQ, v.val = 0 ∨ v.val ∈ support → ∀ x : H, loc v (δ x) = 0 ↔
    localize r.side v.val (rootKernel x).val.2 ∈ kummer v.val
  good : ∀ (p : ℕ) (hp : p.Prime), ¬p ∣ 2*3*11*71*r.twist.natAbs →
    ∀ x : H, loc ⟨p,.inr hp⟩ (δ x) = 0 ↔ Unramified p (rootKernel x).val.2
  point : ∀ (p : ℕ) (hp : p = 0 ∨ p.Prime), p = 0 ∨ p ∈ support → ∀ (w : Witness),
    w.check r.side r.twist p = true → Witness.Point r.side r.twist p hp w →
    Witness.avoidsZero w →
    w.squareclassRepresentative r.twist (theta r.side) ≠ 0 →
    localize r.side p (witnessClass r w) ∈ kummer p

variable {loc δ}

def toClass (D : DescentMaps loc δ r) := D.rootKernel.trans (project r.side)

theorem local_points (hr : r ∈ allRuns) (D : DescentMaps loc δ r)
    {row : LocalRow} (hw : row ∈ r.localRows) :
    ∀ x ∈ imageOf r row, x ∈ D.kummer row.place := by
  intro x hx
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp hx
  have hc := List.all_eq_true.mp allRuns_checked r hr
  obtain ⟨hp,ht⟩ := check_contains_points hc hw h
  have hrow := List.all_eq_true.mp hc row hw
  have hpw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrow).2).1
  exact D.point _ hp (listed_place hr hw) w (List.all_eq_true.mp hpw w h) ht
    (witness_avoids_zero hr hw h) (witness_nonzero hr hw h)

theorem all_local (hr : r ∈ allRuns) (D : DescentMaps loc δ r) (x : H) :
    x ∈ selmer loc δ ↔ Supported (placesOf r) (toClass D x) ∧
      ∀ row ∈ r.localRows, localize r.side row.place (toClass D x) ∈ D.kummer row.place := by
  rw [selmer_iff,good_tests (valid_run hr).1]
  constructor
  · intro h
    constructor
    · intro p hp ho
      exact (D.good p hp (mt (support_iff hr p hp).mpr ho) x).mp (h _)
    · intro row hw
      exact (D.compare ⟨_,position hr hw⟩ (listed_place hr hw) x).mp (h _)
  · rintro ⟨hs,hw⟩ ⟨p,hp⟩
    by_cases h : p = 0 ∨ p ∈ placesOf r
    · obtain ⟨row,hrw,rfl⟩ := (place_rows hr p).mpr h
      exact (D.compare ⟨_,hp⟩ (listed_place hr hrw) x).mpr (hw _ hrw)
    · have hn := fun he => h (Or.inl he)
      have hq := hp.resolve_left hn
      have ho := fun he => h (Or.inr he)
      exact (D.good p hq (mt (support_iff hr _ hq).mpr ho) x).mpr (hs p hq ho)

abbrev RowEvidence (r : Run) := ∀ row ∈ r.localRows, Nonempty (Realized r row)

theorem archived_rows {r : Run} (hr : r ∈ allRuns) : RowEvidence r := by
  intro row hw
  by_cases h0 : row.place = 0
  · exact real_rows hr hw h0
  by_cases h2 : row.place = 2
  · exact Dya.dyadic_rows hr hw h2
  exact odd_rows hr hw h0 h2

theorem matrix_test (hr : r ∈ allRuns) (D : DescentMaps loc δ r)
    (b : Fin r.columns.length → Bool) :
    evalColumns r.columns b = 0 ↔ ∀ row ∈ r.localRows,
      localize r.side row.place (globalBasis hr b).val ∈ D.kummer row.place := by
  rw [evalColumns_ofFn,Run.zero_iff_rows (List.all_eq_true.mp allRuns_checked r hr),basis_pick]
  refine forall_congr' fun row => forall_congr' fun hw => ?_
  let v : PlaceQ := ⟨_,position hr hw⟩
  obtain ⟨e⟩ := archived_rows hr row hw
  exact (e.local_test _ (D.finite v (listed_place hr hw)) (local_points hr D hw)
    (by rw [rows_dim hr hw]; exact D.bound v (listed_place hr hw)) _).symm

def selmerEquiv (hr : r ∈ allRuns) (D : DescentMaps loc δ r) :
    selmer loc δ ≃ Solutions r.columns 0 := by
  let f : Solutions r.columns 0 → H := fun b => (toClass D).symm (globalBasis hr b.val).val
  have h (b : Solutions r.columns 0) : f b ∈ selmer loc δ := by
    unfold f
    rw [all_local hr D,Equiv.apply_symm_apply]
    exact ⟨(globalBasis hr b.val).property,(matrix_test hr D b.val).mp b.property⟩
  let i : Solutions r.columns 0 → selmer loc δ := fun b => ⟨f b,h b⟩
  refine (Equiv.ofBijective i ⟨?_,?_⟩).symm
  · intro u v he
    have he' : f u = f v := congrArg Subtype.val he
    exact Subtype.ext ((globalBasis hr).injective (Subtype.ext ((toClass D).symm.injective he')))
  · rintro ⟨x,hx⟩
    obtain ⟨hs,hm⟩ := (all_local hr D x).mp hx
    obtain ⟨b,hb⟩ := (globalBasis hr).surjective ⟨toClass D x,hs⟩
    have hb' : (globalBasis hr b).val = toClass D x := congrArg Subtype.val hb
    have hz : evalColumns r.columns b = 0 := (matrix_test hr D b).mpr (by rw [hb']; exact hm)
    refine ⟨⟨b,hz⟩,Subtype.ext ?_⟩
    exact (toClass D).symm_apply_eq.mpr hb'

theorem selmer_card (hr : r ∈ allRuns) (D : DescentMaps loc δ r) :
    Nat.card (selmer loc δ) = 2^r.nullity := by
  rw [Nat.card_congr (selmerEquiv hr D),Nat.card_eq_fintype_card,archived_solution_counts hr]

theorem sha_two_finite (hr : r ∈ allRuns) (D : DescentMaps loc δ r)
    (h2 : ∀ x : G, x ∈ δ.range ↔ (2:ℕ) • x = 0) : Finite (Two (primary loc)) := by
  have : Finite (selmer loc δ) := Finite.of_injective _ (selmerEquiv hr D).injective
  exact Finite.of_surjective _ (onto loc δ h2)

theorem actual_count {T M : Type} [AddCommGroup T] [AddCommGroup M] [Finite T]
    [Fintype (Two (primary loc))] (hr : r ∈ allRuns) (D : DescentMaps loc δ r)
    (rank : ℕ) (e : M ≃+ (Fin rank → ℤ) × T) (two : Nat.card (Two T) = 2)
    (i : M →+ H) (pt : i.ker = (nsmulAddMonoidHom (α:=M) 2).range)
    (ex : i.range = δ.ker) (h2 : ∀ x : G, x ∈ δ.range ↔ (2:ℕ) • x = 0) :
    KummerCount (primary loc) rank (2^r.nullity) := by
  have he := selmer_count loc rank e two i δ pt ex h2 r.columns (selmerEquiv hr D)
  have hc := archived_solution_counts hr
  rw [card_solutions] at hc
  rwa [hc] at he

theorem actual_nat_count {T M : Type} [AddCommGroup T] [AddCommGroup M] [Finite T]
    (hr : r ∈ allRuns) (D : DescentMaps loc δ r)
    (rank : ℕ) (e : M ≃+ (Fin rank → ℤ) × T) (two : Nat.card (Two T) = 2)
    (i : M →+ H) (pt : i.ker = (nsmulAddMonoidHom (α:=M) 2).range)
    (ex : i.range = δ.ker) (h2 : ∀ x : G, x ∈ δ.range ↔ (2:ℕ) • x = 0) :
    2^r.nullity = 2^(rank+1) * Nat.card (Two (primary loc)) := by
  have := sha_two_finite hr D h2
  let : Fintype (Two (primary loc)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact actual_count hr D rank e two i pt ex h2

end
#print axioms archived_rows
#print axioms matrix_test
#print axioms selmer_card
#print axioms actual_count
#print axioms actual_nat_count

end
end Seven.Descent.Global
