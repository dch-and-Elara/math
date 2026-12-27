import Persistence.Selected
import Marked.StationaryLimit
import Width.WordRatio

open Matrix Filter Set MeasureTheory Width
open scoped Topology BigOperators Classical ENNReal BoundedContinuousFunction
namespace Persistence
noncomputable section
variable {L X I : Type} [Fintype I] [DecidableEq I] [Countable L]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace L] [DiscreteTopology L]
    [MeasurableSpace (Path L X)] [BorelSpace (Path L X)] [HasOuterApproxClosed (Path L X)]
variable {B : L → Matrix I I ℝ} {v : X → I → ℝ}

theorem minimum_support (G : Gauge B v) (μ : ProbabilityMeasure (Path L X)) (h : law B v μ) :
    ∃ (ν : ProbabilityMeasure (Path L X)) (S : Finset I), law B v ν ∧ Strong B v S ν := by
  obtain ⟨ν,S,hl,hpos,hmin⟩ := minimal G.coord μ h
  refine ⟨ν,S,hl,?_⟩
  by_contra hs
  obtain ⟨q,ht,hf,hlim⟩ := selected_column G hl hpos hs
  have hg (p : Path L X) : 0 ≤ recurrenceResidual B v G.coord p :=
    le_min zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨ρ,hinv,hexact,hface⟩ := Width.Marked.stationary_exact_positive_closed_limit q
    (face v S) (closed_face G.coord S) _ hg hlim hf ht
  refine hface (hmin ρ ⟨hinv,hexact.mono fun p he t => ?_⟩)
  simpa [shiftPath,add_comm (1:ℤ)] using
    (recurrenceResidual_eq_zero B v G.coord (shiftPath t p)).mp (he t)

lemma matrixWord_forward (a : ℕ → L) (n : ℕ) :
    matrixWord (B ∘ a) n = forward B a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matrixWord,forward,ih]; rfl

/-- The stationary exact law can be replaced by one admitting a fixed
positive-length return with a uniformly large input coordinate. -/
theorem positive_column (G : Gauge B v) (μ : ProbabilityMeasure (Path L X)) (h : law B v μ) :
    ∃ (ν : ProbabilityMeasure (Path L X)) (S : Finset I) (D : Set (Path L X))
      (ell : ℕ) (w : Fin ell → L) (Q : Matrix I I ℝ) (j : I) (a : ℝ),
      law B v ν ∧ MeasurableSet D ∧ ν.toMeasure D ≠ 0 ∧ 0 < ell ∧ j ∈ S ∧ 0 < a ∧
      (∀ i k, 0 ≤ Q i k) ∧ (∀ i ∈ S, 0 < Q i j) ∧
      ∀ p ∈ D, mask v (p 0).2 = S ∧ mask v (p (ell:ℤ)).2 = S ∧
        a ≤ v (p 0).2 j ∧ (∀ k : Fin ell, letters p k.val = w k) ∧
        matrixWord (B ∘ letters p) ell = Q := by
  obtain ⟨ν,S,hl,ell,w,j,hpos,hj,hc,hcol⟩ := minimum_support G μ h
  let E := cylinder v S ell w
  have hm : MeasurableSet E := cylinder_measurable G.coord S ell w
  let P (n : ℕ) : Set (Path L X) := {z | 1 / ((n:ℝ)+1) ≤ v (z 0).2 j}
  have meas (n) : MeasurableSet (P n) :=
    (isClosed_le continuous_const ((continuous_apply j).comp
      (G.coord.comp (continuous_snd.comp (continuous_apply 0))))).measurableSet
  have cov : ∀ᵐ z ∂ν.toMeasure.restrict E, ∃ n, z ∈ P n := by
    filter_upwards [ae_restrict_mem hm] with z hz
    have mem : mask v (z 0).2 = S := hz.1.1
    have hzj : 0 < v (z 0).2 j := (in_mask _ _ _).mp (by rw [mem]; exact hj)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hzj
    exact ⟨n,hn.le⟩
  obtain ⟨n,hn⟩ := positive_piece ν.toMeasure E hc P cov meas
  obtain ⟨z,_,hz⟩ := nonempty_of_measure_ne_zero hn
  refine ⟨ν,S,P n ∩ E,ell,w,forward B (letters z) ell,j,1 / ((n:ℝ)+1),
    hl,(meas n).inter hm,hn,hpos,hj,by positivity,
    fun i k => entries G _ _ k i,hcol z hz,?_⟩
  rintro p ⟨hp,hE⟩
  refine ⟨hE.1.1,?_,hp,hE.2,?_⟩
  · simpa [shiftPath,hit] using hE.1.2
  · rw [matrixWord_forward]
    exact same_prefix ell fun t ht => (hE.2 ⟨t,ht⟩).trans (hz.2 ⟨t,ht⟩).symm

#print axioms minimum_support
#print axioms positive_column
end
end Persistence
