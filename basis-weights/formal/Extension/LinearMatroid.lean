import Extension.Linear
import Mathlib.LinearAlgebra.Dimension.Constructions

open Set Submodule

namespace SS3

variable {E K : Type*} [Field K] [Finite E] {n : ℕ}

private theorem finrank_span_image_of_indep {v : E → Fin n → K} {I : Set E}
    (hI : LinearIndepOn K v I) : Module.finrank K (span K (v '' I)) = I.ncard := by
  let := Fintype.ofFinite I
  have hRange : Set.range (fun i : I => v i) = v '' I := by
    rw [Set.range_comp' v (Subtype.val : I → E), Subtype.range_coe]
  rw [← hRange, finrank_span_eq_card hI, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem column_augment (v : E → Fin n → K) {I J : Set E}
    (hI : LinearIndepOn K v I) (hJ : LinearIndepOn K v J) (hIJ : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ LinearIndepOn K v (insert e I) := by
  classical
  have hex : ∃ e ∈ J, v e ∉ span K (v '' I) := by
    by_contra! h
    have hle : span K (v '' J) ≤ span K (v '' I) := by
      apply span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      exact h e he
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_image_of_indep hJ, finrank_span_image_of_indep hI] at hd
    exact (not_le_of_gt hIJ) hd
  obtain ⟨e, he, hspan⟩ := hex
  exact ⟨e, he, fun heI => hspan (subset_span ⟨e, heI, rfl⟩), hI.insert hspan⟩

/-- The matroid on the column indices, with linear independence as its independence predicate. -/
noncomputable def colMat (v : E → Fin n → K) : Matroid E :=
  (IndepMatroid.ofFinite (Set.toFinite (univ : Set E)) (LinearIndepOn K v)
    (linearIndepOn_empty K v) (fun {_ _} hJ hIJ => hJ.mono hIJ)
    (fun {_ _} hI hJ hIJ => column_augment v hI hJ hIJ) (fun {_} _ => subset_univ _)).matroid

@[simp] theorem colMat_ground (v : E → Fin n → K) : (colMat v).E = univ := rfl

@[simp] theorem colMat_indep_iff (v : E → Fin n → K) (I : Set E) :
    (colMat v).Indep I ↔ LinearIndepOn K v I :=
  IndepMatroid.matroid_indep_iff

/-- The rank of every subset of indices is the dimension of the span of its columns. -/
theorem colMat_rk (v : E → Fin n → K) (X : Set E) :
    rk (colMat v) X = Module.finrank K (span K (v '' X)) := by
  classical
  obtain ⟨I, hI⟩ := (colMat v).exists_isBasis X (by rw [colMat_ground]; exact subset_univ _)
  have hLinear := (colMat_indep_iff v I).mp hI.indep
  have hspan : span K (v '' X) = span K (v '' I) := by
    apply le_antisymm _ (span_mono (image_mono hI.subset))
    apply span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    by_contra hout
    have hins := (colMat_indep_iff v (insert e I)).mpr (hLinear.insert hout)
    exact hout (subset_span ⟨e, hI.mem_of_insert_indep he hins, rfl⟩)
  rw [rk, hI.eRk_eq_encard, ← Set.ncard_def, hspan, finrank_span_image_of_indep hLinear]

theorem colMat_linearModel (v : E → Fin n → K) : LinearModel (colMat v) K :=
  ⟨n, v, fun X => (colMat_rk v X).symm⟩

end SS3
