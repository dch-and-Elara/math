import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Cauchy–Binet over a commutative ring, indexed by subsets of the middle type. -/

open Equiv Finset Function Matrix

namespace SS3

noncomputable section

variable {I E R : Type*} [Fintype I]

/-- Column or row subsets of the square dimension. -/
abbrev MinorIndex (I E : Type*) [Fintype I] := {s : Finset E // s.card = Fintype.card I}

/-- An enumeration of the columns or rows in a minor. -/
def minorEquiv (s : MinorIndex I E) : I ≃ (s.val : Type _) :=
  Fintype.equivOfCardEq (s.property.symm.trans (Fintype.card_coe _).symm)

def minorEmbedding (s : MinorIndex I E) : I ↪ E :=
  (minorEquiv s).toEmbedding.trans (Function.Embedding.subtype (· ∈ s.val))

private def minorRange (p : I ↪ E) : MinorIndex I E :=
  ⟨univ.map p, by simp⟩

private theorem minorRange_permute (s : MinorIndex I E) (σ : Perm I) :
    minorRange (σ.toEmbedding.trans (minorEmbedding s)) = s := by
  apply Subtype.ext
  ext e
  change e ∈ univ.map (σ.toEmbedding.trans (minorEmbedding s)) ↔ e ∈ s.val
  constructor
  · rintro he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact (minorEquiv s (σ i)).property
  · intro he
    let i := ((σ.trans (minorEquiv s)).symm ⟨e, he⟩)
    exact Finset.mem_map.mpr ⟨i, mem_univ _,
      congrArg Subtype.val ((σ.trans (minorEquiv s)).apply_symm_apply ⟨e, he⟩)⟩

private theorem exists_minor_permute (s : MinorIndex I E) (p : I ↪ E) (hp : minorRange p = s) :
    ∃ σ : Perm I, σ.toEmbedding.trans (minorEmbedding s) = p := by
  let lift (i : I) : s.val := ⟨p i, by
    rw [← hp]
    exact Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hinj : Injective lift := fun i j h => p.injective (congrArg Subtype.val h)
  let order := Equiv.ofBijective lift ((Fintype.bijective_iff_injective_and_card lift).2
    ⟨hinj, Fintype.card_congr (minorEquiv s)⟩)
  refine ⟨order.trans (minorEquiv s).symm, ?_⟩
  ext i
  change ((minorEquiv s) ((minorEquiv s).symm (order i))).val = p i
  rw [Equiv.apply_symm_apply]
  rfl

variable [Fintype E] [DecidableEq I] [DecidableEq E] [CommRing R]

private theorem det_mul_eq_sum_embeddings (A : Matrix I E R) (B : Matrix E I R) :
    (A * B).det = ∑ p : I ↪ E, (∏ i, A i (p i)) * (B.submatrix p id).det := by
  classical
  let rows (i : I) (j : E) : I → R := A i j • B j
  let term (p : I → E) := (∏ i, A i (p i)) * (B.submatrix p id).det
  have hmul : (fun i => ∑ j, rows i j) = (A * B : Matrix I I R) := by
    funext i j
    simp [rows, Matrix.mul_apply, Finset.sum_apply]
  have hsum : (A * B).det = ∑ p : I → E, term p := by
    change Matrix.detRowAlternating.toMultilinearMap (A * B) = _
    rw [← hmul, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Matrix.detRowAlternating.map_smul_univ (fun i => A i (p i)) (fun i => B (p i))
  have hzero (p : I → E) (hp : ¬ Injective p) : term p = 0 := by
    unfold Function.Injective at hp
    push Not at hp
    obtain ⟨i, j, h, hij⟩ := hp
    exact mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq hij (congrArg (fun k => B k) h))
  rw [hsum]
  calc
    _ = ∑ p : I → E with Injective p, term p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp h => ?_
      exact hzero p (fun hinj => h (Finset.mem_filter.mpr ⟨hp, hinj⟩))
    _ = ∑ p : I ↪ E, term p := by
      refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : I ↪ E))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg (fun p : I ↪ E => ⇑p) h)
        (fun p _ => ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.injective⟩, by ext; rfl⟩)
        (fun _ _ => rfl)

/-- The rectangular Cauchy–Binet formula, with one square minor per subset on each side. -/
theorem det_mul_eq_sum_minors (A : Matrix I E R) (B : Matrix E I R) :
    (A * B).det = ∑ s : MinorIndex I E,
      (A.submatrix id (minorEmbedding s)).det * (B.submatrix (minorEmbedding s) id).det := by
  classical
  rw [det_mul_eq_sum_embeddings, ← Finset.sum_fiberwise univ minorRange]
  refine Finset.sum_congr rfl fun s _ => ?_
  let term (p : I ↪ E) := (∏ i, A i (p i)) * (B.submatrix p id).det
  let index (σ : Perm I) := σ.toEmbedding.trans (minorEmbedding s)
  have hReindex : (∑ σ : Perm I, term (index σ)) =
      ∑ p : I ↪ E with minorRange p = s, term p := by
    refine Finset.sum_bij (fun σ _ => index σ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, minorRange_permute s σ⟩
    · intro σ _ τ _ h
      ext i
      exact (minorEmbedding s).injective (congrArg (fun p : I ↪ E => p i) h)
    · intro p hp
      obtain ⟨σ, hσ⟩ := exists_minor_permute s p (Finset.mem_filter.mp hp).2
      exact ⟨σ, Finset.mem_univ _, hσ⟩
  rw [← hReindex, ← Matrix.det_transpose (A.submatrix id (minorEmbedding s)),
    Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hB : (B.submatrix (index σ) id).det =
      ((Equiv.Perm.sign σ : ℤ) : R) * (B.submatrix (minorEmbedding s) id).det :=
    Matrix.det_permute σ (B.submatrix (minorEmbedding s) id)
  unfold term
  rw [hB]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  ac_rfl

end

end SS3
