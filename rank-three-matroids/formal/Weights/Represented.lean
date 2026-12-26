import Weights.Choices
import Weights.Periods
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Finite.Sigma
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Journal.Weights

open Set
open scoped BigOperators

variable {K E G Q : Type*} [Field K] [AddCommGroup G] [AddCommGroup Q] {r : ℕ}

/-- Columns of a square minor, given by an ordered family of column indices. -/
def basisMatrix (v : E → Fin r → K) (b : Fin r → E) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => v (b j) i

/-- Ordered bases of a rank-`r` column representation in `K^r`. -/
def IsColumnBasis (v : E → Fin r → K) (b : Fin r → E) : Prop := (basisMatrix v b).det ≠ 0

theorem IsColumnBasis.injective {v : E → Fin r → K} {b : Fin r → E} (hb : IsColumnBasis v b) :
    Function.Injective b := by
  intro i j he
  by_contra hij
  exact hb (Matrix.det_zero_of_column_eq hij fun k => congrArg (fun e => v e k) he)

theorem IsColumnBasis.ne_zero_column {v : E → Fin r → K} {b : Fin r → E}
    (hb : IsColumnBasis v b) (j : Fin r) : v (b j) ≠ 0 := by
  intro he
  exact hb (Matrix.det_eq_zero_of_column_eq_zero j fun i => congrFun he i)

theorem IsColumnBasis.linearIndependent {v : E → Fin r → K} {b : Fin r → E}
    (hb : IsColumnBasis v b) : LinearIndependent K (v ∘ b) :=
  Matrix.linearIndependent_cols_of_det_ne_zero hb

def basisSums (v : E → Fin r → K) (W : E → Set G) : Set G :=
  Set.ofPred (ChoiceValues (IsColumnBasis v) (fun e g => g ∈ W e) (fun labels => ∑ i, labels i))

def singleBasisSums (v : E → Fin r → K) (w : E → G) : Set G :=
  Set.ofPred (SingleValues (IsColumnBasis v) w (fun labels => ∑ i, labels i))

def projectedLists (q : G →+ Q) (W : E → Set G) : E → Set Q := fun e => q '' W e

abbrev Copy (W : E → Set G) := LabelledCopy (fun e g => g ∈ W e)

theorem basisSums_eq_singleBasisSums_copies (v : E → Fin r → K) (W : E → Set G) :
    basisSums v W = singleBasisSums (fun c : Copy W => v c.1) (fun c => c.2.val) :=
  congrArg Set.ofPred (choiceValues_eq_singleValues_copies (IsColumnBasis v) _ _)

omit [AddCommGroup G] in
theorem columnBasis_copies_exists {v : E → Fin r → K} {W : E → Set G}
    (hb : ∃ b, IsColumnBasis v b) (hne : ∀ e, (W e).Nonempty) :
    ∃ b : Fin r → Copy W, IsColumnBasis (fun c : Copy W => v c.1) b := by
  classical
  obtain ⟨b, hb⟩ := hb
  exact ⟨fun i => ⟨b i, (hne (b i)).choose, (hne (b i)).choose_spec⟩, hb⟩

theorem basisSums_nonempty {v : E → Fin r → K} {W : E → Set G}
    (hb : ∃ b, IsColumnBasis v b) (hne : ∀ e, (W e).Nonempty) : (basisSums v W).Nonempty := by
  classical
  obtain ⟨b, hb⟩ := hb
  exact ⟨_, b, hb, fun i => (hne (b i)).choose, fun i => (hne (b i)).choose_spec, rfl⟩

theorem basisSums_finite [Finite E] (v : E → Fin r → K) (W : E → Set G)
    (hfin : ∀ e, (W e).Finite) : (basisSums v W).Finite := by
  rw [basisSums_eq_singleBasisSums_copies]
  have : ∀ e, Finite (W e) := hfin
  have : Finite (Copy W) := inferInstanceAs (Finite (Σ e, W e))
  refine (Set.finite_range (fun b : Fin r → Copy W => ∑ i, (b i).2.val)).subset ?_
  rintro s ⟨b, _, rfl⟩
  exact ⟨b, rfl⟩

theorem singleBasisSums_finite [Finite E] (v : E → Fin r → K) (w : E → G) :
    (singleBasisSums v w).Finite := by
  refine (Set.finite_range (fun b : Fin r → E => ∑ i, w (b i))).subset ?_
  rintro s ⟨b, _, rfl⟩
  exact ⟨b, rfl⟩

theorem basisSums_projectedLists (v : E → Fin r → K) (W : E → Set G) (q : G →+ Q) :
    basisSums v (projectedLists q W) = q '' basisSums v W :=
  congrArg Set.ofPred (choiceValues_image (IsColumnBasis v) (fun e g => g ∈ W e)
    q (fun labels => ∑ i, labels i) (fun labels => ∑ i, labels i)
    (fun labels => by simp))

theorem singleBasisSums_comp (v : E → Fin r → K) (w : E → G) (q : G →+ Q) :
    singleBasisSums v (q ∘ w) = q '' singleBasisSums v w :=
  congrArg Set.ofPred (singleValues_image (IsColumnBasis v) w q
    (fun labels => ∑ i, labels i) (fun labels => ∑ i, labels i)
    (fun labels => by simp))

/-- Rank of the elements admitting `g`, computed in the original representation. -/
noncomputable def fibreRank (v : E → Fin r → K) (W : E → Set G) (g : G) : ℕ :=
  Module.finrank K (Submodule.span K (v '' {e | g ∈ W e}))

/-- The ranks of the weight fibres, summed over their finite support. -/
noncomputable def fibreRankSum (v : E → Fin r → K) (W : E → Set G) : ℕ :=
  ∑ᶠ g, fibreRank v W g

def singletonLists (w : E → G) : E → Set G := fun e => {w e}

omit [AddCommGroup G] in
theorem fibreRank_copies (v : E → Fin r → K) (W : E → Set G) (g : G) :
    fibreRank (fun c : Copy W => v c.1) (singletonLists fun c => c.2.val) g = fibreRank v W g := by
  have heq : (fun c : Copy W => v c.1) '' {c | g ∈ singletonLists (fun c => c.2.val) c} =
      v '' {e | g ∈ W e} := by
    ext x
    constructor
    · rintro ⟨⟨e, w, hw⟩, he, rfl⟩
      change g = w at he
      exact ⟨e, he.symm ▸ hw, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, g, he⟩, rfl, rfl⟩
  exact congrArg (fun s : Set (Fin r → K) => Module.finrank K (Submodule.span K s)) heq

omit [AddCommGroup G] in
theorem fibreRankSum_copies (v : E → Fin r → K) (W : E → Set G) :
    fibreRankSum (fun c : Copy W => v c.1) (singletonLists fun c => c.2.val) = fibreRankSum v W :=
  finsum_congr (fibreRank_copies v W)

omit [AddCommGroup G] in
theorem fibreRank_zero_of_unattained (v : E → Fin r → K) (W : E → Set G) (g : G)
    (hg : ¬ ∃ e, g ∈ W e) : fibreRank v W g = 0 := by
  have he : {e | g ∈ W e} = (∅ : Set E) := Set.eq_empty_iff_forall_notMem.mpr
    fun e he => hg ⟨e, he⟩
  simp [fibreRank, he]

/-- Reindexing a fibre rank sum along a homomorphism injective on the labels. -/
theorem fibreRankSum_single_comp [Finite E] (v : E → Fin r → K) (w : E → G) (q : G →+ Q)
    (hq : InjOn q (range w)) :
    fibreRankSum v (singletonLists (q ∘ w)) = fibreRankSum v (singletonLists w) := by
  classical
  let labels := (Set.finite_range w).toFinset
  have hm (g : G) : g ∈ labels ↔ g ∈ range w := Set.Finite.mem_toFinset _
  have hh : InjOn q (labels : Set G) := fun _ ha _ hb he => hq ((hm _).mp ha) ((hm _).mp hb) he
  unfold fibreRankSum
  rw [finsum_eq_sum_of_support_subset (s := labels.image q),
    finsum_eq_sum_of_support_subset (s := labels), Finset.sum_image hh]
  · apply Finset.sum_congr rfl
    intro g hg
    have heq : {e | q g ∈ singletonLists (q ∘ w) e} = {e | g ∈ singletonLists w e} := by
      ext e
      exact ⟨fun he => hq ((hm g).mp hg) ⟨e, rfl⟩ he, fun he => congrArg (fun z : G => q z) he⟩
    exact congrArg (fun s : Set E => Module.finrank K (Submodule.span K (v '' s))) heq
  · intro g hg
    by_contra hn
    apply hg
    apply fibreRank_zero_of_unattained
    rintro ⟨e, he⟩
    exact hn ((hm g).mpr ⟨e, he.symm⟩)
  · intro z hz
    by_contra hn
    apply hz
    apply fibreRank_zero_of_unattained
    rintro ⟨e, he⟩
    exact hn (Finset.mem_image.mpr ⟨w e, (hm _).mpr ⟨e, rfl⟩, he.symm⟩)

theorem basisSums_rank_zero (v : E → Fin 0 → K) (W : E → Set G) : basisSums v W = {0} := by
  ext g
  constructor
  · rintro ⟨b, _, w, _, hw⟩
    simpa using hw.symm
  · intro hg
    have hg' : g = 0 := hg
    subst g
    exact ⟨Fin.elim0, by simp [IsColumnBasis, Matrix.det_fin_zero], Fin.elim0,
      fun i => i.elim0, by simp⟩

omit [AddCommGroup G] in
theorem fibreRankSum_rank_zero (v : E → Fin 0 → K) (W : E → Set G) : fibreRankSum v W = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro g
  unfold fibreRank
  let : Subsingleton (Fin 0 → K) := inferInstance
  have he : Submodule.span K (v '' {e | g ∈ W e}) = ⊥ := Submodule.eq_bot_of_subsingleton
  exact (congrArg (fun P : Submodule K (Fin 0 → K) => Module.finrank K P) he).trans
    (finrank_bot K (Fin 0 → K))

end Journal.Weights

#print axioms Journal.Weights.IsColumnBasis.injective
#print axioms Journal.Weights.basisSums_finite
#print axioms Journal.Weights.basisSums_eq_singleBasisSums_copies
#print axioms Journal.Weights.basisSums_projectedLists
#print axioms Journal.Weights.fibreRankSum_copies
#print axioms Journal.Weights.fibreRankSum_single_comp
#print axioms Journal.Weights.basisSums_rank_zero
#print axioms Journal.Weights.fibreRankSum_rank_zero
