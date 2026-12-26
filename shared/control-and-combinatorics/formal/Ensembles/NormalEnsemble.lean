
import Gaussian.QuantumTensorApproximation
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Journal.Gaussian

open Set Filter UniformSpace
open scoped TensorProduct InnerProductSpace Topology

abbrev TensorHilbert (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  Completion (H ⊗[ℂ] K)

/-- Countable ensemble presentation of a normalized positive state.
The weights are nonnegative and sum to one. Orthogonality is not required. -/
structure NormalTensorEnsemble (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  weight : ℕ → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : HasSum weight 1
  ket : ℕ → TensorHilbert H K
  ket_norm : ∀ i, ‖ket i‖ = 1

noncomputable def ensembleExpectation {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (p : ℕ → ℝ) (ψ : ℕ → L) (T : L →L[ℂ] L) : ℂ :=
  ∑' i, (p i : ℂ) * ⟪ψ i, T (ψ i)⟫_ℂ

private theorem unit_expectation_norm {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (T : L →L[ℂ] L) {ψ : L} (hψ : ‖ψ‖ = 1) :
    ‖⟪ψ, T ψ⟫_ℂ‖ ≤ ‖T‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hψ, one_mul]
  simpa [hψ] using T.le_opNorm ψ

theorem summable_ensembleExpectation {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] {p : ℕ → ℝ} (hp : Summable p) (hn : ∀ i, 0 ≤ p i)
    {ψ : ℕ → L} (hψ : ∀ i, ‖ψ i‖ = 1) (T : L →L[ℂ] L) :
    Summable (fun i => (p i : ℂ) * ⟪ψ i, T (ψ i)⟫_ℂ) := by
  apply (hp.mul_right ‖T‖).of_norm_bounded
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn i)]
  exact mul_le_mul_of_nonneg_left (unit_expectation_norm T (hψ i)) (hn i)

private theorem ensembleExpectation_norm_sub_lt {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] {p : ℕ → ℝ} (hp : HasSum p 1) (hn : ∀ i, 0 ≤ p i)
    {ψ φ : ℕ → L} (hψ : ∀ i, ‖ψ i‖ = 1) (hφ : ∀ i, ‖φ i‖ = 1)
    {η : ℝ} (hη : 0 < η) (N : ℕ) (htail : (∑' i, p (i + N)) < η / 4)
    (T : L →L[ℂ] L) (hT : ‖T‖ ≤ 1)
    (hfront : ∀ i < N, ‖⟪ψ i, T (ψ i)⟫_ℂ - ⟪φ i, T (φ i)⟫_ℂ‖ ≤ η / 2) :
    ‖ensembleExpectation p ψ T - ensembleExpectation p φ T‖ < η := by
  let e (i : ℕ) := ⟪ψ i, T (ψ i)⟫_ℂ - ⟪φ i, T (φ i)⟫_ℂ
  let r (i : ℕ) := (p i : ℂ) * e i
  have hψsum := summable_ensembleExpectation hp.summable hn hψ T
  have hφsum := summable_ensembleExpectation hp.summable hn hφ T
  have hrs : Summable r := by
    simpa only [r, e, mul_sub] using hψsum.sub hφsum
  have he : ensembleExpectation p ψ T - ensembleExpectation p φ T = ∑' i, r i := by
    simp only [ensembleExpectation, r, e, mul_sub, hψsum.tsum_sub hφsum]
  have hpart : (∑ i ∈ Finset.range N, p i) ≤ 1 :=
    hp.tsum_eq ▸ hp.summable.sum_le_tsum _ (fun i _ => hn i)
  have hfirst : ‖∑ i ∈ Finset.range N, r i‖ ≤ η / 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, ‖r i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range N, p i * (η / 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [show ‖r i‖ = p i * ‖e i‖ by
          simp [r, Complex.norm_real, Real.norm_of_nonneg (hn i)]]
        exact mul_le_mul_of_nonneg_left (hfront i (Finset.mem_range.mp hi)) (hn i)
      _ ≤ _ := by rw [← Finset.sum_mul]; simpa using
        mul_le_mul_of_nonneg_right hpart (by linarith : 0 ≤ η / 2)
  have hpTail := hp.summable.comp_injective (fun i j hij => Nat.add_right_cancel hij : Function.Injective (fun i : ℕ => i + N))
  have hsecond : ‖∑' i, r (i + N)‖ ≤ (∑' i, p (i + N)) * 2 := by
    apply tsum_of_norm_bounded (hpTail.hasSum.mul_right 2)
    intro i
    have he2 : ‖e (i + N)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [unit_expectation_norm T (hψ (i + N)), unit_expectation_norm T (hφ (i + N))])
    rw [show ‖r (i + N)‖ = p (i + N) * ‖e (i + N)‖ by
      simp [r, Complex.norm_real, Real.norm_of_nonneg (hn (i + N))]]
    exact mul_le_mul_of_nonneg_left he2 (hn (i + N))
  rw [he, ← hrs.sum_add_tsum_nat_add N]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- A countable ensemble can be approximated simultaneously on all
contractions by a finite-range ensemble supported on a single pair of
finite-dimensional local subspaces. The tail is assigned one unit vector,
preserving normalization exactly. -/
theorem NormalTensorEnsemble.finite_local_approx {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (s : NormalTensorEnsemble H K) {η : ℝ} (hη : 0 < η) :
    ∃ (E : Submodule ℂ H) (F : Submodule ℂ K),
      Module.Finite ℂ E ∧ Module.Finite ℂ F ∧
      ∃ φ : ℕ → E ⊗[ℂ] F, Set.Finite (Set.range φ) ∧ (∀ i, ‖φ i‖ = 1) ∧
        ∀ T : TensorHilbert H K →L[ℂ] TensorHilbert H K, ‖T‖ ≤ 1 →
          ‖ensembleExpectation s.weight s.ket T -
            ensembleExpectation s.weight
              (fun i => ((TensorProduct.mapIncl E F (φ i) : H ⊗[ℂ] K) : TensorHilbert H K)) T‖ < η := by
  classical
  obtain ⟨N, htail⟩ := ((tendsto_sum_nat_add s.weight).eventually_lt_const
    (by linarith : 0 < η / 4)).exists
  have approx (i : Fin (N + 1)) :
      ∃ z : H ⊗[ℂ] K, ‖z‖ = 1 ∧
        ‖s.ket i - (z : TensorHilbert H K)‖ < η / 4 := by
    obtain ⟨E, F, _, _, w, hw, hd⟩ := unitVector_finite_local_support_approx
      (s.ket i) (s.ket_norm i) (by linarith : 0 < η / 4)
    exact ⟨TensorProduct.mapIncl E F w,
      ((TensorProduct.mapInclIsometry E F).norm_map w).trans hw, hd⟩
  choose z hz using approx
  obtain ⟨E, F, hE, hF, hrange⟩ := TensorProduct.exists_finite_submodule_of_setFinite
    (Set.range z) (Set.finite_range z)
  have preimage (i : Fin (N + 1)) :
      ∃ v : E ⊗[ℂ] F, TensorProduct.mapIncl E F v = z i :=
    hrange (Set.mem_range_self i)
  choose v hv using preimage
  let index (i : ℕ) : Fin (N + 1) := ⟨min i N, by omega⟩
  let φ (i : ℕ) := v (index i)
  let lift (i : ℕ) : TensorHilbert H K := (TensorProduct.mapIncl E F (φ i) : H ⊗[ℂ] K)
  have hnorm (i : ℕ) : ‖φ i‖ = 1 := by
    calc
      _ = ‖TensorProduct.mapIncl E F (φ i)‖ :=
        ((TensorProduct.mapInclIsometry E F).norm_map (φ i)).symm
      _ = ‖z (index i)‖ := by dsimp [φ]; rw [hv]
      _ = 1 := (hz _).1
  have hlift (i : ℕ) : ‖lift i‖ = 1 := by
    rw [show lift i = ((TensorProduct.mapIncl E F (φ i) : H ⊗[ℂ] K) :
      TensorHilbert H K) from rfl, Completion.norm_coe]
    exact ((TensorProduct.mapInclIsometry E F).norm_map (φ i)).trans (hnorm i)
  refine ⟨E, F, hE, hF, φ, (Set.finite_range v).subset ?_, hnorm, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨index i, rfl⟩
  · intro T hT
    apply ensembleExpectation_norm_sub_lt s.weight_sum s.weight_nonneg s.ket_norm hlift hη N htail T hT
    intro i hi
    have hi' : (index i : ℕ) = i := min_eq_left hi.le
    have hd : ‖s.ket i - lift i‖ < η / 4 := by
      have hz' := (hz (index i)).2
      rw [hi'] at hz'
      simpa only [lift, φ, hv] using hz'
    exact (vectorExpectation_distance T hT (s.ket_norm i) (hlift i)).trans
      (by linarith)

#print axioms summable_ensembleExpectation
#print axioms NormalTensorEnsemble.finite_local_approx

end Journal.Gaussian
