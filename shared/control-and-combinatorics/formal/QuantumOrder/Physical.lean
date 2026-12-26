import QuantumOrder.Reduction
import QuantumScalar.Projection
import Localization.Asymptotic

namespace Journal.QuantumOrder
open Journal.Shorting Journal.KernelBound Journal.Gaussian Journal.Gaussian.Threshold
open Journal.QuantumScalar MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal Topology Function
noncomputable section
variable {d : ℕ} {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

def cellEffort (σ t : ℝ) (v : Signal d) (S : Set (Signal d)) : ℝ :=
  t * (∫ x in S, zeroGain v x ∂sourceLaw d σ)

omit [Fintype ι] in
theorem cellEffort_biUnion (σ t : ℝ) (v : Signal d) (S : ι → Set (Signal d))
    (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S)) (J : Finset ι) :
    cellEffort σ t v (⋃ i ∈ J, S i) = ∑ i ∈ J, cellEffort σ t v (S i) := by
  unfold cellEffort
  rw [integral_biUnion_finset J (fun i _ => hm i) (fun _ _ _ _ h => hd h)
    (fun _ _ => (zeroGain_integrable σ v).integrableOn), Finset.mul_sum]

def lossBound (σ ε t H : ℝ) (e : Signal d) (S : ι → Set (Signal d))
    (B : ι → Mat n) (T : Mat n) (β u : ℝ) : Prop :=
  let W := modeWindow σ ε t e
  let v := H • e
  let p i := (sourceLaw d σ).real (S i)
  ∃ L : Signal d → ℝ, IntegrableOn L W ∧ (∀ z, 0 ≤ L z) ∧
      (∀ z, ∀ F : Mat n, F.IsHermitian →
        L z ≤ (noiseLikelihood z).toReal * tracePair T (F*F) +
          (noiseLikelihood (z-v)).toReal *
            tracePair (weightedRows p B) ((F-H • 1)*(F-H • 1))) ∧
      ∑ i, (B i).trace.re * cellEffort σ t v (S i) - β * (∫ z in W, L z) ≤
        T.trace.re * (u * t * rareMassScale σ t)

/-- Uniform over every Hilbert dimension and every number of source bins.
The mass condition is on the union, with no lower bound on the reference trace. -/
theorem eventually_lossBound {σ ε ω u : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hu : weightedScalarMaximum σ ω < u) (hu₀ : 0 ≤ u) (d : ℕ) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ᶠ t in cheapLimit,
      let R := observationScale t
      ∀ (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n]
        (e : Signal d) (S : ι → Set (Signal d)) (H c : ℝ) (T : Mat n) (B : ι → Mat n),
        ‖e‖ = 1 → (∀ i, MeasurableSet (S i)) → Pairwise (Disjoint on S) →
        |H / R - signalRadius σ| ≤ δ → |c - 1| ≤ δ →
        Real.log ((sourceLaw d σ).real (⋃ i, S i) / rareMassScale σ t) ≤ δ * R ^ 2 →
        T.PosSemidef → (∀ i, (B i).PosSemidef) → (∀ i, B i ≼ T) →
        lossBound σ ε t H e S B T (ω*c) u := by
  obtain ⟨δ,hδ,hδ',h⟩ := eventually_eventGain_le hσ hε hω hω₁ hu d
  refine ⟨δ,hδ,hδ',?_⟩
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ a b => ⟨a,b⟩⟩
  filter_upwards [h,ht] with t hscalar ht
  intro R ι n _ _ _ e S H c T B he hm hd hH hc hlog hT hB hle
  have hR := (Journal.Localization.observationScale_parameters ht.1 ht.2).1
  have hP : 0 < rareMassScale σ t := div_pos (phi_pos _) hR
  refine reduce_matrix (H • e) H (modeWindow σ ε t e)
    (fun i => (sourceLaw d σ).real (S i)) (fun i => cellEffort σ t (H • e) (S i))
    (fun _ => measureReal_nonneg) (mul_nonneg (mul_nonneg hu₀ ht.1.le) hP.le)
    ?_ T hT B hB hle
  intro J
  let A := ⋃ i ∈ J, S i
  let m := (sourceLaw d σ).real A / rareMassScale σ t
  have hA : MeasurableSet A := MeasurableSet.biUnion (Finset.countable_toSet J) (fun i _ => hm i)
  have hs : A ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hl : Real.log m ≤ δ * R^2 := by
    rcases (show 0 ≤ m from div_nonneg measureReal_nonneg hP.le).eq_or_lt with h0|h0
    · rw [← h0,Real.log_zero]; positivity
    exact (Real.log_le_log h0 (div_le_div_of_nonneg_right (measureReal_mono hs) hP.le)).trans hlog
  have hsum : (sourceLaw d σ).real A = ∑ i ∈ J, (sourceLaw d σ).real (S i) :=
    measureReal_biUnion_finset (fun _ _ _ _ h => hd h) (fun i _ => hm i) (fun _ _ => measure_ne_top _ _)
  rw [← hsum,← cellEffort_biUnion σ t (H • e) S hm hd J]
  refine hscalar e A H H m c _ he hA hH hH hl hc (div_mul_cancel₀ _ hP.ne').symm ?_
  exact le_of_eq (mul_assoc _ _ _)

#print axioms eventually_lossBound
end
end Journal.QuantumOrder
