import Persistence.Collapse
import Generic.Main

open Matrix Filter Set MeasureTheory Width
open scoped Topology BigOperators Classical ENNReal BoundedContinuousFunction
namespace Persistence
noncomputable section

variable {L X I : Type} [Fintype I] [DecidableEq I] [Countable L]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace L] [DiscreteTopology L]
    [MeasurableSpace (Path L X)] [BorelSpace (Path L X)]
variable {B : L → Matrix I I ℝ} {v : X → I → ℝ}

def frequent (q : Path L X) (E : Set (Path L X)) : Prop :=
  ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ (↑(n+1) : ℝ≥0∞)⁻¹ * ↑(((Finset.range (n+1)).filter
      (fun j : ℕ => shiftPath (j:ℤ) q ∈ E)).card)

def cutoff (q : Path L X) : Prop :=
  ∀ t : ℤ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set L, K.Finite ∧ ∀ n : ℕ,
    (↑(n+1) : ℝ≥0∞)⁻¹ * ↑(((Finset.range (n+1)).filter
      (fun j : ℕ => (q (t+(j:ℤ))).1 ∉ K)).card) ≤ ε

theorem selected_column (G : Gauge B v) {S : Finset I} {μ : ProbabilityMeasure (Path L X)}
    (hm : law B v μ) (hpos : μ.toMeasure (hit v S) ≠ 0) (h : ¬ Strong B v S μ) :
    ∃ q : Path L X, cutoff q ∧ frequent q (face v S) ∧
      Tendsto (fun n : ℕ => recurrenceResidual B v G.coord (shiftPath (n:ℤ) q)) atTop (𝓝 0) := by
  obtain ⟨p,hp,⟨he,hw,hr⟩,⟨c,hc,hf⟩,ht⟩ :=
    Width.Generic.exists_generic_point μ hm.1 (hit v S) (measurable_hit G.coord S)
      hpos _ (hm.2.and ((weak_ae h).and (returns (S:=S) G.coord hm)))
  obtain ⟨q,heq,sub,conv⟩ := collapse G p hp he (hw hp) (hr hp)
  refine ⟨q,?_,⟨c,hc,?_⟩,conv⟩
  · unfold cutoff
    simpa only [heq] using ht
  · filter_upwards [hf] with n hn
    refine hn.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hr,hj'⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hr,sub j hj'⟩

#print axioms selected_column
end
end Persistence
