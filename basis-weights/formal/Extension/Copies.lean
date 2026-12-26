import SS3.Theorem

/-! Parallel copies turn list weights into single weights on an abstract matroid. -/

open Set

namespace SS3

variable {E G : Type*}

/-- One copy for each allowed pair of an element and a label. -/
abbrev Copy (W : E → Set G) := {p : E × G // p.2 ∈ W p.1}

def copyProj (W : E → Set G) (x : Copy W) : E := x.val.1

def copyWeight (W : E → Set G) (x : Copy W) : G := x.val.2

/-- The ground set consists of the copies whose original element lies in `M.E`. -/
def copyMat (M : Matroid E) (W : E → Set G) : Matroid (Copy W) := M.comap (copyProj W)

@[simp] theorem copyMat_ground (M : Matroid E) (W : E → Set G) :
    (copyMat M W).E = copyProj W ⁻¹' M.E := rfl

/-- Install with `letI := finite_copy W hf` when the group itself may be infinite. -/
theorem finite_copy [Finite E] (W : E → Set G) (hf : ∀ e, (W e).Finite) : Finite (Copy W) := by
  let labels : Set G := ⋃ e, W e
  let : Finite labels := Set.finite_iUnion hf
  let embed (x : Copy W) : E × labels :=
    (copyProj W x, ⟨copyWeight W x, Set.mem_iUnion.2 ⟨copyProj W x, x.property⟩⟩)
  refine Finite.of_injective embed (fun x y h => Subtype.ext ?_)
  have hProj : (embed x).1 = (embed y).1 := congrArg Prod.fst h
  exact Prod.ext hProj (congrArg (fun p : E × labels => (p.2 : G)) h)

private theorem copy_ground_subset_range (M : Matroid E) (W : E → Set G)
    (hW : ∀ e ∈ M.E, (W e).Nonempty) : M.E ⊆ Set.range (copyProj W) := by
  intro e he
  obtain ⟨g, hg⟩ := hW e he
  exact ⟨⟨(e, g), hg⟩, rfl⟩

theorem copyMat_isBase_iff (M : Matroid E) (W : E → Set G)
    (hW : ∀ e ∈ M.E, (W e).Nonempty) {B : Set (Copy W)} :
    (copyMat M W).IsBase B ↔ M.IsBase (copyProj W '' B) ∧ Set.InjOn (copyProj W) B := by
  rw [copyMat, Matroid.comap_isBase_iff,
    Set.image_preimage_eq_of_subset (copy_ground_subset_range M W hW), Matroid.isBasis_ground_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩,
    fun h => ⟨h.1, h.2, Set.image_subset_iff.mp h.1.subset_ground⟩⟩

theorem eRk_copyMat (M : Matroid E) (W : E → Set G) (X : Set (Copy W)) :
    (copyMat M W).eRk X = M.eRk (copyProj W '' X) := Matroid.eRk_comap M X

theorem rk_copyMat (M : Matroid E) (W : E → Set G) (X : Set (Copy W)) :
    rk (copyMat M W) X = rk M (copyProj W '' X) := congrArg ENat.toNat (eRk_copyMat M W X)

theorem eRank_copyMat (M : Matroid E) (W : E → Set G) (hW : ∀ e ∈ M.E, (W e).Nonempty) :
    (copyMat M W).eRank = M.eRank := by
  rw [← (copyMat M W).eRk_univ_eq, eRk_copyMat, Set.image_univ,
    M.eRk_eq_eRank (copy_ground_subset_range M W hW)]

theorem rank_copyMat (M : Matroid E) (W : E → Set G) (hW : ∀ e ∈ M.E, (W e).Nonempty) :
    rank (copyMat M W) = rank M := congrArg ENat.toNat (eRank_copyMat M W hW)

/-- Projecting a set of labelled copies records which elements can use a label in `C`. -/
theorem copyProj_image_preimage (W : E → Set G) (C : Set G) :
    copyProj W '' (copyWeight W ⁻¹' C) = {e | ∃ g ∈ W e, g ∈ C} := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨copyWeight W x, x.property, hx⟩
  · rintro ⟨g, hg, hC⟩
    exact ⟨⟨(e, g), hg⟩, hC, rfl⟩

theorem rk_copyMat_preimage (M : Matroid E) (W : E → Set G) (C : Set G) :
    rk (copyMat M W) (copyWeight W ⁻¹' C) = rk M {e | ∃ g ∈ W e, g ∈ C} := by
  rw [rk_copyMat, copyProj_image_preimage]

theorem rk_copyMat_ground_sdiff_preimage (M : Matroid E) (W : E → Set G) (C : Set G) :
    rk (copyMat M W) ((copyMat M W).E \ copyWeight W ⁻¹' C) =
      rk M {e | ∃ g ∈ W e, g ∉ C} := by
  rw [Set.sdiff_eq_compl_inter, ← Set.preimage_compl, rk, Matroid.eRk_inter_ground, ← rk,
    rk_copyMat_preimage]
  rfl

private theorem copy_fibre_eq_preimage (W : E → Set G) (g : G) :
    fibre (fun x => {copyWeight W x}) g = copyWeight W ⁻¹' {g} := by
  ext x
  exact eq_comm

theorem rk_copyMat_fibre (M : Matroid E) (W : E → Set G) (g : G) :
    rk (copyMat M W) (fibre (fun x => {copyWeight W x}) g) = rk M (fibre W g) := by
  rw [copy_fibre_eq_preimage, rk_copyMat_preimage]
  congr 1
  ext e
  simp [fibre]

theorem rk_copyMat_ground_sdiff_fibre (M : Matroid E) (W : E → Set G) (g : G) :
    rk (copyMat M W) ((copyMat M W).E \ fibre (fun x => {copyWeight W x}) g) =
      rk M {e | ∃ h ∈ W e, h ≠ g} := by
  rw [copy_fibre_eq_preimage, rk_copyMat_ground_sdiff_preimage]
  rfl

theorem mass_copyMat (M : Matroid E) (W : E → Set G) :
    mass (copyMat M W) (fun x => {copyWeight W x}) = mass M W :=
  finsum_congr fun g => rk_copyMat_fibre M W g

/-- Choosing a label on each member of a base gives the same sums as choosing bases of copies. -/
theorem sums_eq_basisSums_copyMat [AddCommGroup G] (M : Matroid E) (W : E → Set G)
    (hW : ∀ e ∈ M.E, (W e).Nonempty) :
    sums M W = basisSums (copyMat M W) (copyWeight W) := by
  classical
  ext s
  constructor
  · rintro ⟨B, hB, f, hf, hsum⟩
    let lift : {e // e ∈ B} ↪ Copy W :=
      ⟨fun e => ⟨(e.val, f e.val), hf e.val e.property⟩,
        fun e e' he => Subtype.ext (congrArg (copyProj W) he)⟩
    have hproj : copyProj W '' (B.attach.map lift : Finset (Copy W)) = (B : Set E) := by
      ext e
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact a.property
      · intro he
        exact ⟨lift ⟨e, he⟩, Finset.mem_map.mpr ⟨⟨e, he⟩, by simp, rfl⟩, rfl⟩
    have hinj : Set.InjOn (copyProj W) (B.attach.map lift : Finset (Copy W)) := by
      intro x hx y hy hxy
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp hy
      exact congrArg lift (Subtype.ext hxy)
    refine ⟨B.attach.map lift, (copyMat_isBase_iff M W hW).2 ⟨hproj.symm ▸ hB, hinj⟩, ?_⟩
    rw [Finset.sum_map]
    exact (Finset.sum_attach B f).trans hsum
  · rintro ⟨B, hB, hsum⟩
    obtain ⟨hbase, hinj⟩ := (copyMat_isBase_iff M W hW).1 hB
    let proj : {x // x ∈ B} → E := fun x => copyProj W x.val
    have hproj : Function.Injective proj := fun x y hxy =>
      Subtype.ext (hinj x.property y.property hxy)
    let f : E → G := Function.extend proj (fun x => copyWeight W x.val) (fun _ => 0)
    have hf (x : Copy W) (hx : x ∈ B) : f (copyProj W x) = copyWeight W x :=
      hproj.extend_apply _ _ ⟨x, hx⟩
    have hbase' : M.IsBase (B.image (copyProj W) : Set E) := by
      simpa only [Finset.coe_image] using hbase
    refine ⟨B.image (copyProj W), hbase', f, ?_, ?_⟩
    · intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      rw [hf x hx]
      exact x.property
    · rw [Finset.sum_image hinj]
      exact (Finset.sum_congr rfl hf).trans hsum

end SS3
