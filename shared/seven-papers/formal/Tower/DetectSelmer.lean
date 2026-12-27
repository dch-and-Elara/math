import Tower.DetectLocal
import Descent.GlobalOddRows

namespace Seven.Tower.Detection
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive Seven.Tower.LocalGlobal
noncomputable section

variable {r : Run} {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ v, AddCommGroup (L v)] {loc : ∀ v, G →+ L v} {δ : H →+ G}

/-- For a selected column it suffices to check the two exceptional places
directly. Odd primes use the verified full local row isomorphisms. -/
theorem from_column (hr : r ∈ allRuns) (D : LocalData loc δ r)
    {t : K r.side} (ht : Column r t)
    (h0 : localize r.side 0 (cl t) ∈ D.kummer 0)
    (h2 : localize r.side 2 (cl t) ∈ D.kummer 2) :
    ∃ x : selmer loc δ, coordinate D x.val = cl t := by
  obtain ⟨b,hb,he⟩ := ht
  let x := (coordinate D).symm (globalBasis hr b).val
  have hx : coordinate D x = (globalBasis hr b).val := Equiv.apply_symm_apply _ _
  refine ⟨⟨x,?_⟩,hx.trans ((basis_pick hr b).trans he)⟩
  apply local_to_selmer hr D x
  · rw [hx]; exact (globalBasis hr b).property
  rw [hx]
  rw [evalColumns_ofFn,Run.zero_iff_rows (List.all_eq_true.mp allRuns_checked r hr)] at hb
  intro row hw
  rw [basis_pick]
  by_cases hz : row.place = 0
  · rw [hz,he]; exact h0
  by_cases ht : row.place = 2
  · rw [ht,he]; exact h2
  obtain ⟨d⟩ := odd_rows hr hw hz ht
  exact span_mem hr D hw d _ (hb row hw)

theorem from_witness (hr : r ∈ allRuns) (D : LocalData loc δ r)
    (i : Fin r.localRows.length) (p : ℕ) (w : Witness)
    (hp : r.localRows[i].place = p) (hw : w ∈ r.localRows[i].witnesses) :
    localize r.side p (witnessClass r w) ∈ D.kummer p := by
  subst p
  exact witness_mem hr D (List.getElem_mem i.isLt) _ (List.mem_map.mpr ⟨w,hw,rfl⟩)

theorem run1 : J1 ∈ allRuns := .tail _ (.head _)
theorem run2 : Archive.J2 ∈ allRuns := .tail _ (.tail _ (.head _))
theorem run3 : Archive.J3 ∈ allRuns := .tail _ (.tail _ (.tail _ (.head _)))

theorem selmer_J1_79 (D : LocalData loc δ Archive.J1) :
    ∃ x : selmer loc δ, coordinate D x.val = cl (L:=E) 79 := by
  apply from_column run1 D J1_79
  · have hh : localize .J 0 (cl 79) = 1 := (localize_real _).mpr (by intro φ; norm_num [map_ofNat])
    exact hh.symm ▸ (D.kummer 0).one_mem
  · exact dyadic_79.symm ▸ (D.kummer 2).one_mem

theorem selmer_J1_h (D : LocalData loc δ Archive.J1) :
    ∃ x : selmer loc δ, coordinate D x.val = cl (L:=E) h := by
  apply from_column run1 D J1_h
  · exact (real_h (d:=79) (by decide)).symm ▸
      from_witness run1 D ⟨0,by decide⟩ 0 (.real (-1)) rfl (by decide)
  · have hh : localize .J 2 (cl h) ∈ D.kummer 2 := by
      rw [dyadic_h1]
      exact from_witness run1 D ⟨1,by decide⟩ 2 quad rfl (by decide)
    exact hh

theorem selmer_J2_19 (D : LocalData loc δ Archive.J2) :
    ∃ x : selmer loc δ, coordinate D x.val = cl (L:=E) 19 := by
  apply from_column run2 D J2_19
  · have hh : localize .J 0 (cl 19) = 1 := (localize_real _).mpr (by intro φ; norm_num [map_ofNat])
    exact hh.symm ▸ (D.kummer 0).one_mem
  · exact dyadic_19.symm ▸ (D.kummer 2).one_mem

theorem selmer_J2_h (D : LocalData loc δ Archive.J2) :
    ∃ x : selmer loc δ, coordinate D x.val = cl (L:=E) h := by
  apply from_column run2 D J2_h
  · exact (real_h (d:=1617299) (by decide)).symm ▸
      from_witness run2 D ⟨0,by decide⟩ 0 (.real (-1)) rfl (by decide)
  · have hh : localize .J 2 (cl h) ∈ D.kummer 2 := by
      rw [dyadic_h2]
      exact (D.kummer 2).mul_mem
        (from_witness run2 D ⟨1,by decide⟩ 2 .branch rfl (by decide))
        (from_witness run2 D ⟨1,by decide⟩ 2 rat rfl (by decide))
    exact hh

theorem selmer_J3_19 (D : LocalData loc δ Archive.J3) :
    ∃ x : selmer loc δ, coordinate D x.val = cl (L:=E) 19 := by
  apply from_column run3 D J3_19
  · have hh : localize .J 0 (cl 19) = 1 := (localize_real _).mpr (by intro φ; norm_num [map_ofNat])
    exact hh.symm ▸ (D.kummer 0).one_mem
  · exact dyadic_19.symm ▸ (D.kummer 2).one_mem

theorem selmer_J3_79 (D : LocalData loc δ Archive.J3) :
    ∃ x : selmer loc δ, coordinate D x.val = cl (L:=E) 79 := by
  apply from_column run3 D J3_79
  · have hh : localize .J 0 (cl 79) = 1 := (localize_real _).mpr (by intro φ; norm_num [map_ofNat])
    exact hh.symm ▸ (D.kummer 0).one_mem
  · exact dyadic_79.symm ▸ (D.kummer 2).one_mem

end
#print axioms selmer_J1_h
#print axioms selmer_J2_h
#print axioms selmer_J3_79
end Seven.Tower.Detection