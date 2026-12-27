import Quantum.Lower
import Quantum.RankBound

open scoped BigOperators Matrix ComplexConjugate ComplexOrder MatrixOrder InnerProductSpace
open Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace Quantum

variable {I R M K : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable [Fintype M] [Fintype K]

theorem dagger_isUnit {A : Sq I} (h : IsUnit A) : IsUnit Aᴴ := by
  obtain ⟨B,hB⟩ := isUnit_iff_exists_inv.mp h
  exact isUnit_iff_exists_inv'.mpr ⟨Bᴴ, by simpa using congrArg conjTranspose hB⟩

private theorem hs_single_diag (A : Sq I) (i : I) :
    hs (single i i 1) A = A i i := by
  simp [hs_eq_trace, conjTranspose_single, trace_single_mul]

private theorem projected_single (G : Sq I) (z : I) :
    G * single z z 1 * Gᴴ = outer (G.col z) (G.col z) := by
  have h : single z z (1 : ℂ) = outer (Pi.single z 1) (Pi.single z 1) := by
    ext i j
    by_cases hi : i = z <;> by_cases hj : j = z <;>
      simp [single, outer, hi, hj] <;> aesop
  rw [h, outer_congruence, mulVec_single]
  simp

private noncomputable def row (B : Matrix I R ℂ) (z : I) : EuclideanSpace ℂ R :=
  WithLp.toLp 2 (fun t => conj (B z t))

private theorem row_inner (A B : Matrix I R ℂ) (z : I) :
    ⟪row A z, row B z⟫_ℂ = (A * Bᴴ : Sq I) z z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  change conj (B z t) * conj (conj (A z t)) = A z t * conj (B z t)
  simp [mul_comm]

private theorem row_eval (A : Matrix I R ℂ) (z : I) (v : EuclideanSpace ℂ R) :
    ⟪row A z, v⟫_ℂ = (A *ᵥ v.ofLp) z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  change v t * conj (conj (A z t)) = A z t * v t
  simp [mul_comm]

/-- The rank bound on a graph with an invertible matrix of measurement columns, all of whose
rank-one outer products belong to the graph. The basis can have arbitrary normalization. -/
theorem generalized_le_measurement (S : Submodule ℂ (Sq I))
    (G : Sq I) (hG : IsUnit G) (hg : ∀ z, outer (G.col z) (G.col z) ∈ S)
    (C : GeneralizedCode S M R K) : Fintype.card M ≤ Fintype.card I := by
  let D := CFC.sqrt C.density
  have hd : Dᴴ = D := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg C.density)).star_eq
  have hDD : D * D = C.density := by
    simpa only [pow_two] using CFC.sq_sqrt C.density C.faithful.posSemidef.nonneg
  have hDinj : Function.Injective D.mulVec := by
    intro v w h
    apply C.faithful.mulVec_injective
    rw [← hDD, ← mulVec_mulVec, ← mulVec_mulVec, h]
  let B (m : M) (j : K) := Gᴴ * C.encoder m j * D
  have hR : 0 < Fintype.card R := by
    by_contra! h
    let _ : IsEmpty R := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simpa using C.trace_one
  apply measurement_rank_bound (fun z m j => row (B m j) z) hR
  · intro z m l hml j k
    have hz := C.cross m l hml j k _ (hg z)
    rw [← projected_single] at hz
    have hh := hs_congruence (single z z 1) (C.encoder m j * C.density * (C.encoder l k)ᴴ) Gᴴ
    rw [conjTranspose_conjTranspose, hs_single_diag, hz] at hh
    rw [row_inner]
    have he : B m j * (B l k)ᴴ = Gᴴ * (C.encoder m j * C.density * (C.encoder l k)ᴴ) * G := by
      simp only [B, conjTranspose_mul, hd, conjTranspose_conjTranspose]
      rw [← hDD]
      simp [Matrix.mul_assoc]
    rwa [he]
  · intro m v hv
    have hzero (j : K) : B m j *ᵥ v.ofLp = 0 := funext fun z => (row_eval _ z v).symm.trans (hv z j)
    have he (j : K) : C.encoder m j *ᵥ (D *ᵥ v.ofLp) = 0 := by
      apply mulVec_injective_of_isUnit (dagger_isUnit hG)
      simpa [mulVec_mulVec, Matrix.mul_assoc, B] using hzero j
    have hz : (∑ j, (C.encoder m j)ᴴ * C.encoder m j) *ᵥ (D *ᵥ v.ofLp) = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, he, mulVec_zero]
    have hvD : D *ᵥ v.ofLp = 0 := C.full_effect m |>.mulVec_injective (hz.trans (mulVec_zero _).symm)
    exact WithLp.ofLp_injective 2 (hDinj (hvD.trans (mulVec_zero _).symm))

variable {d : ℕ} [NeZero d] {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem fourier_isUnit : IsUnit (fourier d) := by
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  apply isUnit_iff_exists_inv'.mpr
  refine ⟨(d : ℂ)⁻¹ • (fourier d)ᴴ, ?_⟩
  simp [fourier_gram, smul_smul, hn]

private theorem tensor_fourier_isUnit : IsUnit (tensor fun _ : κ => fourier d) := by
  obtain ⟨F,hF⟩ := isUnit_iff_exists_inv.mp (fourier_isUnit (d := d))
  exact isUnit_iff_exists_inv.mpr ⟨tensor fun _ : κ => F, tensor_inverse hF⟩

private theorem tensor_fourier_projector (z : κ → Fin d) :
    outer ((tensor fun _ : κ => fourier d).col z) ((tensor fun _ : κ => fourier d).col z) ∈
      power (κ := κ) (graphZero (Fin d)) := by
  apply Submodule.subset_span
  refine ⟨fun k => ⟨_, fourier_projector (z k)⟩, ?_⟩
  ext i j
  simp only [outer, tensor, col_apply, map_prod, Finset.prod_mul_distrib]

private theorem effect_mulVec_eq_zero {J : Type} [Fintype J]
    (E : J → Matrix I R ℂ) (v : R → ℂ)
    (h : (∑ j, (E j)ᴴ * E j) *ᵥ v = 0) (j : J) : E j *ᵥ v = 0 := by
  have he (k : J) :
      star v ⬝ᵥ (((E k)ᴴ * E k) *ᵥ v) = star (E k *ᵥ v) ⬝ᵥ (E k *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have hs : ∑ k, star (E k *ᵥ v) ⬝ᵥ (E k *ᵥ v) = 0 := by
    simp only [← he, ← dotProduct_sum, ← sum_mulVec, h, dotProduct_zero]
  exact dotProduct_star_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => dotProduct_star_self_nonneg _)).mp
      hs j (Finset.mem_univ j))

private theorem effect_congr {J : Type} [Fintype J] (Q : Sq I) (hQ : IsUnit Q)
    (E : J → Matrix I R ℂ) (he : (∑ j, (E j)ᴴ * E j).PosDef) :
    (∑ j, (Q * E j)ᴴ * (Q * E j)).PosDef := by
  let A : Sq R := ∑ j, (Q * E j)ᴴ * (Q * E j)
  have ha : A.PosSemidef := posSemidef_sum _ fun j _ => posSemidef_conjTranspose_mul_self _
  apply ha.posDef_iff_mulVec_injective.mpr
  change Function.Injective ⇑(mulVecLin A)
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv' : A *ᵥ v = 0 := hv
  have hE (j : J) : E j *ᵥ v = 0 := by
    apply mulVec_injective_of_isUnit hQ
    rw [mulVec_mulVec, mulVec_zero]
    exact effect_mulVec_eq_zero (fun j => Q * E j) v hv' j
  apply he.mulVec_injective
  rw [mulVec_zero, sum_mulVec]
  exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, hE, mulVec_zero]

private noncomputable def pullCode {J L : Type} [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] (S : Submodule ℂ (Sq J)) (P₀ : Sq J)
    (hQ : IsUnit (tensor fun _ : L => P₀))
    (C : GeneralizedCode (power (κ := L) (congrGraph P₀ S)) M R K) :
    GeneralizedCode (power (κ := L) S) M R K := by
  let Q := tensor (fun _ : L => P₀)
  let E (m : M) (j : K) := Q * C.encoder m j
  have hEf (m : M) : (∑ j, (E m j)ᴴ * E m j).PosDef :=
    effect_congr Q hQ (C.encoder m) (C.full_effect m)
  refine ⟨C.density, C.faithful, C.trace_one, E, hEf, ?_⟩
  intro m l hml j k
  have hc : Q * (C.encoder m j * C.density * (C.encoder l k)ᴴ) * Qᴴ ∈
      perp (power (κ := L) S) :=
    (mem_perp_power_congrGraph (Q := P₀) (S := S)).mp (C.cross m l hml j k)
  have he : E m j * C.density * (E l k)ᴴ =
      Q * (C.encoder m j * C.density * (C.encoder l k)ᴴ) * Qᴴ := by
    dsimp only [E]
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  exact he ▸ hc

theorem near_generalized_upper {ε : ℝ} (hε : ε ≠ 0)
    (C : GeneralizedCode (power (κ := κ) (graphNear d ε)) M R K) :
    Fintype.card M ≤ d ^ Fintype.card κ := by
  have hQ : IsUnit (tensor fun _ : κ => (columns (d := d) ε)⁻¹) := by
    obtain ⟨_, hqp⟩ := columns_cancel (d := d) hε
    exact isUnit_iff_exists_inv.mpr ⟨tensor fun _ : κ => columns ε, tensor_inverse hqp⟩
  let Z := pullCode (graphZero (Fin d)) (columns (d := d) ε)⁻¹ hQ C
  have h : Fintype.card M ≤ Fintype.card (κ → Fin d) :=
    generalized_le_measurement (power (κ := κ) (graphZero (Fin d)))
      (tensor fun _ : κ => fourier d)
      (tensor_fourier_isUnit (κ := κ) (d := d)) (tensor_fourier_projector (κ := κ) (d := d))
      Z
  simpa only [Fintype.card_fun, Fintype.card_fin] using h

end Quantum

#print axioms Quantum.near_generalized_upper
