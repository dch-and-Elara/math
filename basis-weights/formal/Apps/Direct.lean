import SS3.Defs
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Sigma

/-! Basis sums, local ranks, and mass for direct sums of matroids. -/

open Set
open scoped Pointwise

namespace SS3

variable {E F G : Type*}

/-- Weight lists on the two tagged summands. -/
def sumWeights (W : E → Set G) (V : F → Set G) : E ⊕ F → Set G := Sum.elim W V

@[simp] theorem sumWeights_inl (W : E → Set G) (V : F → Set G) (e : E) :
    sumWeights W V (Sum.inl e) = W e := rfl

@[simp] theorem sumWeights_inr (W : E → Set G) (V : F → Set G) (e : F) :
    sumWeights W V (Sum.inr e) = V e := rfl

theorem project_sumWeights {Q : Type*} [AddCommGroup G] [AddCommGroup Q] (q : G →+ Q)
    (W : E → Set G) (V : F → Set G) :
    project q (sumWeights W V) = sumWeights (project q W) (project q V) := by
  funext e
  cases e <;> rfl

private theorem coe_toLeft (B : Finset (E ⊕ F)) :
    (B.toLeft : Set E) = Sum.inl ⁻¹' (B : Set (E ⊕ F)) := by
  ext e
  exact Finset.mem_toLeft

private theorem coe_toRight (B : Finset (E ⊕ F)) :
    (B.toRight : Set F) = Sum.inr ⁻¹' (B : Set (E ⊕ F)) := by
  ext e
  exact Finset.mem_toRight

theorem sums_directSum [AddCommGroup G] (M : Matroid E) (N : Matroid F) (W : E → Set G) (V : F → Set G) :
    sums (M.sum N) (sumWeights W V) = sums M W + sums N V := by
  ext s
  constructor
  · rintro ⟨B, hB, f, hf, hsum⟩
    obtain ⟨hLeft, hRight⟩ := Matroid.sum_isBase_iff.1 hB
    rw [← coe_toLeft B] at hLeft
    rw [← coe_toRight B] at hRight
    refine Set.mem_add.2 ⟨∑ e ∈ B.toLeft, f (Sum.inl e), ?_,
      ∑ e ∈ B.toRight, f (Sum.inr e), ?_, ?_⟩
    · exact ⟨B.toLeft, hLeft, f ∘ Sum.inl, fun e he => hf _ (Finset.mem_toLeft.1 he), rfl⟩
    · exact ⟨B.toRight, hRight, f ∘ Sum.inr, fun e he => hf _ (Finset.mem_toRight.1 he), rfl⟩
    · exact (Finset.sum_sum_eq_sum_toLeft_add_sum_toRight B f).symm.trans hsum
  · intro hs
    obtain ⟨x, ⟨B, hB, f, hf, hsumB⟩, y, ⟨C, hC, g, hg, hsumC⟩, rfl⟩ := Set.mem_add.1 hs
    have hbase : (M.sum N).IsBase ((B.disjSum C : Finset (E ⊕ F)) : Set (E ⊕ F)) := by
      rw [Matroid.sum_isBase_iff, ← coe_toLeft, ← coe_toRight,
        Finset.toLeft_disjSum, Finset.toRight_disjSum]
      exact ⟨hB, hC⟩
    refine ⟨B.disjSum C, hbase, Sum.elim f g, ?_, ?_⟩
    · rintro (e | e) he
      · exact hf e (Finset.inl_mem_disjSum.1 he)
      · exact hg e (Finset.inr_mem_disjSum.1 he)
    · rw [Finset.sum_disjSum]
      exact congrArg₂ (· + ·) hsumB hsumC

private theorem rk_eq_card_of_isBasis' {α : Type*} {M : Matroid α} {B : Finset α}
    {X : Set α} (hB : M.IsBasis' (B : Set α) X) : rk M X = B.card := by
  rw [rk, hB.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]

private theorem rk_univ_eq_rank {α : Type*} (M : Matroid α) : rk M Set.univ = rank M := by
  rw [rk, rank, Matroid.eRk_eq_eRank (Set.subset_univ _)]

theorem rk_directSum [Finite E] [Finite F] (M : Matroid E) (N : Matroid F) (X : Set (E ⊕ F)) :
    rk (M.sum N) X = rk M (Sum.inl ⁻¹' X) + rk N (Sum.inr ⁻¹' X) := by
  obtain ⟨I, hI⟩ := (M.sum N).exists_isBasis' X
  let B := (Set.toFinite I).toFinset
  have hB : (M.sum N).IsBasis' (B : Set (E ⊕ F)) X := by
    simpa only [B, Set.Finite.coe_toFinset] using hI
  have hgroundL : Sum.inl ⁻¹' (M.sum N).E = M.E := by
    ext e
    simp [Matroid.sum_ground, Set.mem_image]
  have hgroundR : Sum.inr ⁻¹' (M.sum N).E = N.E := by
    ext e
    simp [Matroid.sum_ground, Set.mem_image]
  obtain ⟨hLeft, hRight⟩ := Matroid.sum_isBasis_iff.1 hB.isBasis_inter_ground
  rw [← coe_toLeft B, Set.preimage_inter, hgroundL, ← Matroid.isBasis'_iff_isBasis_inter_ground] at hLeft
  rw [← coe_toRight B, Set.preimage_inter, hgroundR, ← Matroid.isBasis'_iff_isBasis_inter_ground] at hRight
  rw [rk_eq_card_of_isBasis' hB, rk_eq_card_of_isBasis' hLeft, rk_eq_card_of_isBasis' hRight,
    Finset.card_toLeft_add_card_toRight]

theorem rank_directSum [Finite E] [Finite F] (M : Matroid E) (N : Matroid F) :
    rank (M.sum N) = rank M + rank N := by
  simpa only [Set.preimage_univ, rk_univ_eq_rank] using rk_directSum M N Set.univ

theorem mass_directSum [Finite E] [Finite F] [Finite G] (M : Matroid E) (N : Matroid F)
    (W : E → Set G) (V : F → Set G) :
    mass (M.sum N) (sumWeights W V) = mass M W + mass N V := by
  let := Fintype.ofFinite G
  have hleft (g : G) : Sum.inl ⁻¹' fibre (sumWeights W V) g = fibre W g := rfl
  have hright (g : G) : Sum.inr ⁻¹' fibre (sumWeights W V) g = fibre V g := rfl
  simp only [mass, finsum_eq_sum_of_fintype, rk_directSum, hleft, hright, Finset.sum_add_distrib]

section Sigma

variable {ι : Type*} {D : ι → Type*}

/-- Weight lists on the tagged disjoint union of an indexed family. -/
def sigmaWeights (W : (i : ι) → D i → Set G) (e : Σ i, D i) : Set G := W e.1 e.2

@[simp] theorem sigmaWeights_mk (W : (i : ι) → D i → Set G) (i : ι) (e : D i) :
    sigmaWeights W ⟨i, e⟩ = W i e := rfl

theorem project_sigmaWeights {Q : Type*} [AddCommGroup G] [AddCommGroup Q] (q : G →+ Q)
    (W : (i : ι) → D i → Set G) :
    project q (sigmaWeights W) = sigmaWeights (fun i => project q (W i)) := rfl

private noncomputable def sigmaSlice (B : Finset (Σ i, D i)) (i : ι) : Finset (D i) :=
  B.preimage (Sigma.mk i) sigma_mk_injective.injOn

private theorem coe_sigmaSlice (B : Finset (Σ i, D i)) (i : ι) :
    (sigmaSlice B i : Set (D i)) = Sigma.mk i ⁻¹' (B : Set (Σ j, D j)) :=
  Finset.coe_preimage _ _

private theorem sigmaSlices_eq [Fintype ι] (B : Finset (Σ i, D i)) :
    Finset.univ.sigma (sigmaSlice B) = B := by
  classical
  exact B.sigma_preimage_mk_of_subset (Finset.subset_univ _)

theorem sums_sigma [AddCommGroup G] [Fintype ι] (M : (i : ι) → Matroid (D i))
    (W : (i : ι) → D i → Set G) :
    sums (Matroid.sigma M) (sigmaWeights W) = ∑ i, sums (M i) (W i) := by
  ext s
  constructor
  · rintro ⟨B, hB, f, hf, hsum⟩
    apply (Set.mem_finsetSum Finset.univ (fun i => sums (M i) (W i)) s).2
    refine ⟨fun i => ∑ e ∈ sigmaSlice B i, f ⟨i, e⟩, ?_, ?_⟩
    · intro i _
      have hbase := Matroid.sigma_isBase_iff.1 hB i
      rw [← coe_sigmaSlice B i] at hbase
      exact ⟨sigmaSlice B i, hbase, fun e => f ⟨i, e⟩,
        fun e he => hf ⟨i, e⟩ (Finset.mem_preimage.1 he), rfl⟩
    · rwa [Finset.sum_sigma', sigmaSlices_eq]
  · intro hs
    obtain ⟨w, hw, hsum⟩ := (Set.mem_finsetSum Finset.univ (fun i => sums (M i) (W i)) s).1 hs
    have hchoose (i : ι) : ∃ B : Finset (D i), (M i).IsBase (B : Set (D i)) ∧
        ∃ f : D i → G, (∀ e ∈ B, f e ∈ W i e) ∧ (∑ e ∈ B, f e) = w i :=
      hw (Finset.mem_univ i)
    choose B hbase f hf hsumB using hchoose
    refine ⟨Finset.univ.sigma B, Matroid.sigma_isBase_iff.2 fun i => ?_, fun e => f e.1 e.2, ?_, ?_⟩
    · simpa only [Finset.coe_sigma, Finset.coe_univ, Set.mk_preimage_sigma (Set.mem_univ i)] using hbase i
    · rintro ⟨i, e⟩ he
      exact hf i e (Finset.mem_sigma.1 he).2
    · rw [Finset.sum_sigma]
      exact (Finset.sum_congr rfl (fun i _ => hsumB i)).trans hsum

theorem rk_sigma [Fintype ι] [∀ i, Finite (D i)] (M : (i : ι) → Matroid (D i))
    (X : Set (Σ i, D i)) : rk (Matroid.sigma M) X = ∑ i, rk (M i) (Sigma.mk i ⁻¹' X) := by
  obtain ⟨I, hI⟩ := (Matroid.sigma M).exists_isBasis' X
  let B := (Set.toFinite I).toFinset
  have hB : (Matroid.sigma M).IsBasis' (B : Set (Σ i, D i)) X := by
    simpa only [B, Set.Finite.coe_toFinset] using hI
  have hcard (i : ι) : rk (M i) (Sigma.mk i ⁻¹' X) = (sigmaSlice B i).card := by
    have hpart := Matroid.sigma_isBasis_iff.1 hB.isBasis_inter_ground i
    rw [← coe_sigmaSlice B i, Set.preimage_inter, Matroid.sigma_ground_eq,
      Set.mk_preimage_sigma (Set.mem_univ i), ← Matroid.isBasis'_iff_isBasis_inter_ground] at hpart
    exact rk_eq_card_of_isBasis' hpart
  simp_rw [rk_eq_card_of_isBasis' hB, hcard, ← Finset.card_sigma, sigmaSlices_eq]

theorem rank_sigma [Fintype ι] [∀ i, Finite (D i)] (M : (i : ι) → Matroid (D i)) :
    rank (Matroid.sigma M) = ∑ i, rank (M i) := by
  simpa only [Set.preimage_univ, rk_univ_eq_rank] using rk_sigma M Set.univ

theorem mass_sigma [Fintype ι] [∀ i, Finite (D i)] [Finite G] (M : (i : ι) → Matroid (D i))
    (W : (i : ι) → D i → Set G) : mass (Matroid.sigma M) (sigmaWeights W) = ∑ i, mass (M i) (W i) := by
  let := Fintype.ofFinite G
  have hslice (g : G) (i : ι) : Sigma.mk i ⁻¹' fibre (sigmaWeights W) g = fibre (W i) g := rfl
  simp only [mass, finsum_eq_sum_of_fintype, rk_sigma, hslice]
  exact Finset.sum_comm

end Sigma

end SS3
