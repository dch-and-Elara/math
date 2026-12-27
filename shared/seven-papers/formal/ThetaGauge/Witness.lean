import ThetaGauge.Gauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators Matrix InnerProductSpace
open Set

namespace ThetaGauge

variable {I D : Type*} [Fintype I] [Fintype D]

private theorem real_inner_toLp (x y : D → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

private theorem pad_dot {m n : ℕ} (hmn : m ≤ n) :
    ∃ pad : (Fin m → ℝ) → (Fin n → ℝ), ∀ x y, pad x ⬝ᵥ pad y = x ⬝ᵥ y := by
  let e : Fin n ≃ Fin m ⊕ Fin (n-m) :=
    (finCongr (Nat.add_sub_of_le hmn).symm).trans finSumFinEquiv.symm
  refine ⟨fun x => Sum.elim x 0 ∘ e, fun x y => ?_⟩
  change (∑ k, Sum.elim x (0 : Fin (n-m) → ℝ) (e k) *
    Sum.elim y (0 : Fin (n-m) → ℝ) (e k)) = x ⬝ᵥ y
  calc
    _ = ∑ k, Sum.elim x (0 : Fin (n-m) → ℝ) k * Sum.elim y 0 k :=
      Equiv.sum_comp e (fun k => Sum.elim x 0 k * Sum.elim y 0 k)
    _ = _ := by
      change (Sum.elim x (0 : Fin (n-m) → ℝ) ⬝ᵥ Sum.elim y 0) = x ⬝ᵥ y
      simp [sumElim_dotProduct_sumElim]

/-- Realize the same Gram matrix in a space of dimension equal to the number of vectors. -/
theorem compress_dot (v : I → D → ℝ) :
    ∃ u : I → Fin (Fintype.card I) → ℝ, ∀ i j, u i ⬝ᵥ u j = v i ⬝ᵥ v j := by
  let f (i : I) : EuclideanSpace ℝ D := WithLp.toLp 2 (v i)
  let S := Submodule.span ℝ (Set.range f)
  let b := stdOrthonormalBasis ℝ S
  let w (i : I) : S := ⟨f i, Submodule.subset_span ⟨i,rfl⟩⟩
  have hdim : Module.finrank ℝ S ≤ Fintype.card I := finrank_range_le_card f
  obtain ⟨pad,hpad⟩ := pad_dot hdim
  refine ⟨fun i => pad ((b.repr (w i)).ofLp), fun i j => ?_⟩
  rw [hpad]
  calc
    _ = ⟪b.repr (w i), b.repr (w j)⟫_ℝ := (real_inner_toLp _ _).symm
    _ = ⟪w i, w j⟫_ℝ := b.repr.inner_map_map _ _
    _ = _ := real_inner_toLp _ _

variable {V : Type*} [Fintype V]

abbrev Coordinates (V : Type*) [Fintype V] := Option V × Fin (Fintype.card (Option V))

def row (u : Coordinates V → ℝ) (i : Option V) : Fin (Fintype.card (Option V)) → ℝ :=
  fun k => u (i,k)

def witnessSpace (Q : V → V → Prop) : Set (Coordinates V → ℝ) :=
  {u | (∀ i, row u i ⬝ᵥ row u i = 1) ∧
    ∀ i j, Q i j → row u (some i) ⬝ᵥ row u (some j) = 0}

def score (w : V → ℝ) (u : Coordinates V → ℝ) : ℝ :=
  ∑ i, w i * (row u none ⬝ᵥ row u (some i))^2

theorem thetaValues_eq_image (Q : V → V → Prop) (w : V → ℝ) :
    Width.thetaValues Q w = score w '' witnessSpace Q := by
  ext a
  constructor
  · rintro ⟨d,h,v,hh,hv,ho,rfl⟩
    let f : Option V → Fin d → ℝ := fun i => i.elim h v
    obtain ⟨u,hu⟩ := compress_dot f
    let z : Coordinates V → ℝ := fun p => u p.1 p.2
    have hr (i : Option V) : row z i = u i := rfl
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · intro i
      rw [hr, hu]
      cases i with
      | none => exact hh
      | some i => exact hv i
    · intro i j hij
      rw [hr,hr,hu]
      exact ho i j hij
    · simp [score, hr, hu, f]
  · rintro ⟨u,⟨hu,ho⟩,rfl⟩
    exact ⟨_,row u none,fun i => row u (some i),hu none,fun i => hu (some i),ho,rfl⟩

private theorem continuous_row_dot (i j : Option V) :
    Continuous (fun u : Coordinates V → ℝ => row u i ⬝ᵥ row u j) := by
  unfold row dotProduct
  fun_prop

theorem continuous_score (w : V → ℝ) : Continuous (score w) := by
  unfold score row dotProduct
  fun_prop

theorem witnessSpace_closed (Q : V → V → Prop) : IsClosed (witnessSpace Q) := by
  have he : witnessSpace Q =
      (⋂ i : Option V, {u | row u i ⬝ᵥ row u i = 1}) ∩
        ⋂ e : {e : V × V // Q e.1 e.2},
          {u | row u (some e.val.1) ⬝ᵥ row u (some e.val.2) = 0} := by
    ext u
    simp only [witnessSpace, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right fun _ => ⟨fun ho e => ho _ _ e.property,
      fun ho i j hij => ho ⟨(i,j),hij⟩⟩
  rw [he]
  exact (isClosed_iInter fun _ => isClosed_eq (continuous_row_dot _ _) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_eq (continuous_row_dot _ _) continuous_const)

theorem witnessSpace_compact (Q : V → V → Prop) : IsCompact (witnessSpace Q) := by
  apply (isCompact_Icc (a := (-1 : Coordinates V → ℝ)) (b := 1)).of_isClosed_subset
    (witnessSpace_closed Q)
  rintro u ⟨hu,_⟩
  have h (p : Coordinates V) : (u p)^2 ≤ 1 := by
    rw [← hu p.1]
    simpa only [dotProduct, row, pow_two, Prod.mk.eta] using
      Finset.single_le_sum (f := fun k => u (p.1,k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ p.2)
  have hab (p : Coordinates V) : |u p| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa using h p
  exact ⟨fun p => (abs_le.mp (hab p)).1, fun p => (abs_le.mp (hab p)).2⟩

theorem weightedTheta_isGreatest (Q : V → V → Prop) (hq : ∀ i j, Q i j → i ≠ j) (w : V → ℝ) :
    IsGreatest (Width.thetaValues Q w) (Width.weightedTheta Q w) := by
  have hn : (witnessSpace Q).Nonempty := by
    obtain ⟨_,ha⟩ := Width.thetaValues_nonempty Q hq w
    rw [thetaValues_eq_image] at ha
    obtain ⟨u,hu,_⟩ := ha
    exact ⟨u,hu⟩
  obtain ⟨u,hu,humax⟩ := (witnessSpace_compact Q).exists_isMaxOn hn (continuous_score w).continuousOn
  have hg : IsGreatest (Width.thetaValues Q w) (score w u) := by
    rw [thetaValues_eq_image]
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact humax hv
  rwa [show Width.weightedTheta Q w = score w u from hg.csSup_eq]

end ThetaGauge

#print axioms ThetaGauge.compress_dot
#print axioms ThetaGauge.thetaValues_eq_image
#print axioms ThetaGauge.weightedTheta_isGreatest
