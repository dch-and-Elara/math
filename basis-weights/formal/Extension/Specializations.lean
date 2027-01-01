import Extension.Blocks
import Extension.Geometry
import Extension.Chords
import Extension.LinearMatroidSums

/-! Concrete entry points without auxiliary matroids or hypothesized inequalities. -/
open Set Journal.Weights
open scoped Pointwise
noncomputable section
namespace SS3
variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

section Components
variable {D : ι → Type*} [∀ i, Finite (D i)] {K : ι → Type*} [∀ i, Field (K i)]
  {N : (i : ι) → Matroid (D i)} {V : (i : ι) → D i → Set G}

/-- Summands may use unrelated representing fields. -/
theorem represented_blocks (h : ∀ i, LinearModel (N i) (K i))
    (hv : ∀ i, Valid (V i)) (hf : ∀ i e, (V i e).Finite) :
    let S := sums (Matroid.sigma N) (sigmaWeights V)
    Nat.card (periods S) * (1 + ∑ i, quotientSpread (N i) (V i) (periods S)) ≤ S.ncard :=
  spread_sigma hv hf (fun i ha => (h i).spread_le ((hv i).project _)
    (fun e => (hf i e).image _) ha)

theorem tame_blocks {p : ι → ℕ} [∀ i, CharP (K i) (p i)]
    (h : ∀ i, LinearModel (N i) (K i)) (hp : ∀ i, (p i).Prime)
    (hv : ∀ i, Valid (V i)) (hf : ∀ i e, (V i e).Finite)
    (ht : let q := periodQuotient (sums (Matroid.sigma N) (sigmaWeights V))
          ∀ i, NoNTorsion (p i) (differenceGroup (labelsOn (N i) (project q (V i))))) :
    let S := sums (Matroid.sigma N) (sigmaWeights V)
    Nat.card (periods S) * (1 + ∑ i, quotientSpread (N i) (V i) (periods S)) ≤ S.ncard :=
  spread_sigma hv hf (fun i ha => (h i).spread_le_tame (hp i) ((hv i).project _)
    (fun e => (hf i e).image _) ha (ht i))

theorem tame_connected_blocks {p : ι → ℕ} [∀ i, CharP (K i) (p i)]
    (h : ∀ i, LinearModel (N i) (K i)) (hp : ∀ i, (p i).Prime)
    (hc : ∀ i, CircuitConnected (N i)) (w : (i : ι) → D i → G)
    (ht : let V := fun i (e : D i) => ({w i e} : Set G)
          let q := periodQuotient (sums (Matroid.sigma N) (sigmaWeights V))
          ∀ i, NoNTorsion (p i) (differenceGroup (basisSums (N i) (q ∘ w i)))) :
    let V := fun i (e : D i) => ({w i e} : Set G)
    let S := sums (Matroid.sigma N) (sigmaWeights V)
    Nat.card (periods S) * (1 + ∑ i, quotientSpread (N i) (V i) (periods S)) ≤ S.ncard := by
  intro V S
  let q := periodQuotient S
  refine spread_sigma (N := N) (V := V) (fun _ _ => singleton_nonempty _)
    (fun _ _ => finite_singleton _) (fun i => ?_)
  have he : project q (V i) = fun e => {(q ∘ w i) e} := funext fun _ => image_singleton
  change SharpBlock _ (project q (V i))
  rw [he]
  exact sharpBlock_connected (hp i) (h i) (hc i) _ (ht i)
end Components

section Chords
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

def chordCounts (A : ι → Set U) : Set (ι → ℕ) :=
  {a | (∑ i, a i) = minkowskiDirectionRank A univ ∧
    ∃ d : (Σ i : ι, Fin (a i)) → U, LinearIndependent ℝ d ∧
      ∀ j, ∃ x ∈ A j.1, ∃ y ∈ A j.1, d j = x-y}

theorem chordCounts_eq (A : ι → Set U) :
    chordCounts A = profileCounts (minkowskiDirectionRank A) := by
  ext a
  constructor
  · rintro ⟨h,hc⟩
    exact (exists_independent_chords_iff_mem_profileCounts A a h).mp hc
  · intro h
    exact ⟨h.1,(exists_independent_chords_iff_mem_profileCounts A a h.1).mpr h⟩

theorem chord_bound (A : ι → Set U) (w : ι → G) :
    profileBound (minkowskiDirectionRank A) w ((fun a : ι → ℕ => ∑ i, a i • w i) '' chordCounts A) := by
  rw [chordCounts_eq]
  exact dimensionProfile_bound (fun i => vectorSpan ℝ (A i)) w

theorem minkowski_bound (A : ι → Set U) (hn : ∀ i, (A i).Nonempty) (w : ι → G) :
    let f (J : Set ι) := Module.finrank ℝ
      (vectorSpan ℝ (∑ i ∈ (Set.toFinite J).toFinset, A i))
    profileBound f w ((fun a : ι → ℕ => ∑ i, a i • w i) '' chordCounts A) := by
  intro f
  have h : minkowskiDirectionRank A = f := funext (minkowskiDirectionRank_eq_finrank_sum A hn)
  rw [← h]
  exact chord_bound A w
end Chords

theorem matrix_twoSided {E K : Type*} [Finite E] [Field K]
    {n : ℕ} (v : E → Fin n → K) {W : E → Set G} (hv : Valid W)
    (hf : ∀ e, (W e).Finite) :
    let S := matrixBasisSums v W
    Nat.card (periods S) * (1 + quotientSpread (colMat v) W (periods S)) ≤ S.ncard := by
  rw [matrixBasisSums_eq_sums_colMat]
  exact (colMat_linearModel v).twoSided hv hf

end SS3
