import Width.IntegerWord
import Width.MatrixLimit
import Width.Loss
import Persistence.Attain
import Mathlib.Topology.Metrizable.Basic

open Filter MeasureTheory Set
open scoped Matrix BigOperators Topology Function

namespace Width

variable {I : Type} [Fintype I] [DecidableEq I]

def ValidGap (q : ℕ) (τ : ℝ) (G : ConeGauge I) :=
  {g : GapLabel q I // ∀ x, (∀ i, 0 ≤ x i) → G.V (g.normalized τ *ᵥ x) ≤ G.V x}

instance (q : ℕ) (τ : ℝ) (G : ConeGauge I) : Countable (ValidGap q τ G) := by
  unfold ValidGap
  infer_instance

instance (q : ℕ) (τ : ℝ) (G : ConeGauge I) : TopologicalSpace (ValidGap q τ G) := ⊥
instance (q : ℕ) (τ : ℝ) (G : ConeGauge I) : DiscreteTopology (ValidGap q τ G) := ⟨rfl⟩
instance (q : ℕ) (τ : ℝ) (G : ConeGauge I) : MeasurableSpace (ValidGap q τ G) := borel _
instance (q : ℕ) (τ : ℝ) (G : ConeGauge I) : BorelSpace (ValidGap q τ G) := ⟨rfl⟩

noncomputable def ValidGap.zeroLabel (q : ℕ) (τ : ℝ) (G : ConeGauge I) :
    ValidGap q τ G := by
  refine ⟨⟨1,Nat.one_pos,0,fun i j => Nat.zero_le _⟩,?_⟩
  intro x hx
  have h : (0 : Matrix I I ℝ) *ᵥ x = 0 := Matrix.zero_mulVec x
  change G.V ((fun _ _ => (0 : ℕ) / τ^1 : Matrix I I ℝ) *ᵥ x) ≤ G.V x
  rw [show (fun _ _ => (↑(0 : ℕ) : ℝ) / τ^1 : Matrix I I ℝ) = 0 by ext i j; simp]
  erw [h]
  exact G.mono 0 x (fun _ => le_rfl) hx

/-- Raw unnormalized states and compressed integral blocks from one finite
    trajectory. The endpoint weights read the original word cardinality. -/
structure CompressedRun (q : ℕ) (τ : ℝ) (G : ConeGauge I) (δ : ℝ) where
  length : ℕ
  cardinality : ℝ
  count : ℕ
  label : ℕ → ValidGap q τ G
  state : ℕ → I → ℝ
  state_nonneg : ∀ j i, 0 ≤ state j i
  state_positive : ∀ j, 0 < G.V (state j)
  step : ∀ j < count,
    ((label j).val.entries.map (Nat.castRingHom ℝ)) *ᵥ state j = state (j+1)
  total_length : ∑ j ∈ Finset.range count, (label j).val.length = length
  density : δ * (length+1 : ℝ) ≤ (count : ℝ)+1
  start : G.V (state 0) = 1
  finish : G.V (state count) = cardinality

noncomputable def CompressedRun.unitState {q τ G δ} (r : CompressedRun (I := I) q τ G δ)
    (j : ℕ) : G.unit := by
  refine ⟨(G.V (r.state j))⁻¹ • r.state j,fun i => mul_nonneg
    (inv_nonneg.mpr (r.state_positive j).le) (r.state_nonneg j i),?_⟩
  rw [G.hom _ _ (inv_nonneg.mpr (r.state_positive j).le) (r.state_nonneg j),
    inv_mul_cancel₀ (r.state_positive j).ne']

noncomputable def CompressedRun.factor {q τ G δ} (r : CompressedRun (I := I) q τ G δ)
    (j : ℕ) : ℝ := normalizedFactor τ (fun k => (r.label k).val.length)
      (fun k => G.V (r.state k)) j

theorem CompressedRun.normalized_step {q τ G δ} (r : CompressedRun (I := I) q τ G δ)
    (j : ℕ) (hj : j < r.count) :
    (r.label j).val.normalized τ *ᵥ (r.unitState j).val = r.factor j • (r.unitState (j+1)).val := by
  have hτj : (r.label j).val.normalized τ =
      (τ^(r.label j).val.length)⁻¹ • (r.label j).val.entries.map (Nat.castRingHom ℝ) := by
    ext i k
    simp [GapLabel.normalized, Matrix.smul_apply, div_eq_mul_inv, smul_eq_mul, mul_comm]
  have hz := (r.state_positive (j+1)).ne'
  simp only [hτj, CompressedRun.unitState, Matrix.mulVec_smul, Matrix.smul_mulVec,
    r.step j hj, smul_smul, CompressedRun.factor, normalizedFactor]
  congr 1
  rw [div_eq_mul_inv, mul_inv]
  field_simp [hz]

theorem CompressedRun.factor_le_one {q τ G δ} (r : CompressedRun (I := I) q τ G δ)
    (hτ : 0 < τ) (j : ℕ) (hj : j < r.count) : r.factor j ≤ 1 := by
  have hb : 0 < r.factor j := div_pos (r.state_positive _) (mul_pos (pow_pos hτ _) (r.state_positive _))
  have hc := (r.label j).property _ (r.unitState j).property.1
  rw [r.normalized_step j hj, G.hom _ _ hb.le (r.unitState _).property.1,
    (r.unitState (j+1)).property.2, mul_one, (r.unitState j).property.2] at hc
  exact hc

theorem CompressedRun.loss_bound {q τ G δ} (r : CompressedRun (I := I) q τ G δ)
    (hτ : 0 < τ) :
    ∑ j ∈ Finset.range r.count, (1-r.factor j) ≤
      r.length * Real.log τ - Real.log r.cardinality := by
  simpa [CompressedRun.factor, r.total_length, r.start, r.finish] using
    compressed_residual_loss τ (fun k => (r.label k).val.length)
      (fun k => G.V (r.state k)) r.count hτ r.state_positive

/-- Almost maximal trajectories of bounded average integral block length
    yield the forbidden stationary attaining word. -/
theorem compressed_no_near_rate {q : ℕ} {τ δ : ℝ} (hτ : 0 < τ)
    (hc : ConjugateAbove τ) (hδ : 0 < δ) (G : ConeGauge I)
    (tests : Finset (MvPolynomial I ℝ))
    (hdesc : ∀ u ∈ G.unit, ∀ y,
      (∀ p ∈ tests, (MvPolynomial.eval y p = 0 ↔ MvPolynomial.eval u p = 0) ∧
        (0 < MvPolynomial.eval y p ↔ 0 < MvPolynomial.eval u p)) → y ∈ G.unit)
    (r : ℕ → CompressedRun q τ G δ)
    (hn : ∀ i, 0 < (r i).length) (hnInf : Tendsto (fun i => (r i).length) atTop atTop)
    (hloss : Tendsto (fun i =>
      ((r i).length * Real.log τ - Real.log (r i).cardinality) / (r i).length) atTop (𝓝 0)) :
    False := by
  classical
  let k : ℕ → ℕ := fun i => (r i).count
  have hk : ∀ i, 0 < k i := by
    intro i
    apply Nat.pos_of_ne_zero
    intro hz
    change (r i).count = 0 at hz
    have he := (r i).total_length
    rw [hz, Finset.sum_range_zero] at he
    exact (hn i).ne' he.symm
  have hkn (i : ℕ) : δ * ((r i).length : ℝ) ≤ 2 * (k i : ℝ) := by
    have h₁ : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
    linarith [(r i).density]
  have hkInf : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro m
    obtain ⟨N,hN⟩ := exists_nat_gt ((2 : ℝ) * m / δ)
    filter_upwards [(tendsto_atTop.1 hnInf) N] with i hi
    have h := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ (r i).length by exact_mod_cast hi) hδ.le
    have h' := (div_lt_iff₀ hδ).mp hN
    exact_mod_cast (show (m : ℝ) ≤ (k i : ℝ) by nlinarith [hkn i])
  obtain ⟨bound,hbound⟩ := exists_nat_gt ((2 : ℝ)/δ)
  have hmean (i : ℕ) : (r i).length ≤ bound * k i := by
    have hh := (div_lt_iff₀ hδ).mp hbound
    have hh' := mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α := ℝ) (k i))
    have hreal : ((r i).length : ℝ) ≤ (bound : ℝ) * k i :=
      (mul_le_mul_iff_of_pos_left hδ).mp (by nlinarith [hkn i])
    exact_mod_cast hreal
  let p : ℕ → ℤ → ValidGap q τ G × G.unit := fun i j =>
    (if 0 ≤ j ∧ j < (k i : ℤ) then (r i).label j.toNat else ValidGap.zeroLabel q τ G,
      (r i).unitState j.toNat)
  have hp (i j : ℕ) (hj : j < k i) : (p i (j : ℤ)).1 = (r i).label j := by simp [p,hj]
  let B : ValidGap q τ G → Matrix I I ℝ := fun g => g.val.normalized τ
  have hlen (i : ℕ) : ∑ j ∈ Finset.range (k i), (p i (j : ℤ)).1.val.length ≤ bound * k i := by
    calc
      _ = ∑ j ∈ Finset.range (k i), ((r i).label j).val.length := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hp i j (Finset.mem_range.mp hj)]
      _ = (r i).length := (r i).total_length
      _ ≤ _ := hmean i
  let : CompactSpace G.unit := isCompact_iff_compactSpace.mp G.compact_unit
  have hf (m : ℕ) : Set.Finite {l : ValidGap q τ G | l.val.length ≤ m} :=
    (finite_gapLabel_cutoff q I m).preimage (Set.injOn_of_injective Subtype.val_injective)
  have hnear : Tendsto (fun i => (k i : ℝ)⁻¹ * ∑ j ∈ Finset.range (k i), (1-(r i).factor j))
      atTop (𝓝 0) := by
    let loss : ℕ → ℝ := fun i => (r i).length * Real.log τ - Real.log (r i).cardinality
    have hnonn (i : ℕ) : 0 ≤ ∑ j ∈ Finset.range (k i), (1-(r i).factor j) :=
      Finset.sum_nonneg (fun j hj => sub_nonneg.mpr ((r i).factor_le_one hτ j (Finset.mem_range.mp hj)))
    have hlossn (i : ℕ) : 0 ≤ loss i := (hnonn i).trans ((r i).loss_bound hτ)
    apply squeeze_zero (g := fun i => (bound:ℝ) * (loss i / (r i).length))
    · exact fun i => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hnonn i)
    · intro i
      have hpos : 0 < (k i : ℝ) := Nat.cast_pos.mpr (hk i)
      have hn' : 0 < ((r i).length : ℝ) := Nat.cast_pos.mpr (hn i)
      calc
        _ ≤ (k i : ℝ)⁻¹ * loss i := mul_le_mul_of_nonneg_left
          ((r i).loss_bound hτ) (inv_nonneg.mpr hpos.le)
        _ ≤ _ := by
          have hratio : ((r i).length : ℝ) / (k i : ℝ) ≤ bound :=
            (div_le_iff₀ hpos).mpr (by exact_mod_cast hmean i)
          convert mul_le_mul_of_nonneg_right hratio (div_nonneg (hlossn i) hn'.le) using 1
          field_simp
    · simpa only [loss, mul_zero] using hloss.const_mul (bound : ℝ)
  obtain ⟨μ,hinv,hex⟩ := normalized_blocks_stationary atTop (fun g : ValidGap q τ G => g.val.length) hf
    B (fun x : G.unit => x.val) continuous_subtypeVal k hk hkInf p 1 bound
    (fun i j h => by simp [p,h,ValidGap.zeroLabel]) hlen (fun i j => (r i).factor j)
    (fun i j hj => (r i).factor_le_one hτ j hj)
    (fun i j hj => by
      rw [show B (p i (j : ℤ)).1 = ((r i).label j).val.normalized τ from congrArg B (hp i j hj)]
      change _ *ᵥ ((r i).unitState (j : ℤ).toNat).val =
        (r i).factor j • ((r i).unitState ((j : ℤ)+1).toNat).val
      rw [Int.toNat_natCast, show ((j : ℤ)+1).toNat = j+1 by omega]
      exact (r i).normalized_step j hj) hnear
  have hB (g : ValidGap q τ G) (i j : I) : 0 ≤ B g i j :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hτ.le _)
  obtain ⟨n,word,v,hn',hv,he⟩ := Persistence.stationary_attainment G B hB
    (fun g => g.property) tests hdesc μ hinv hex
  exact no_normalized_word_fixed_vector hτ hc G (fun j => (word j).val)
    (fun j => (word j).property) n hn' v hv he

end Width


