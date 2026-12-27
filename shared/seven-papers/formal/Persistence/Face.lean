import Persistence.Normalize
import Width.MatrixLimit
import Width.Return

open Matrix Filter Set MeasureTheory Width
open scoped Topology BigOperators Classical ENNReal BoundedContinuousFunction
namespace Persistence
noncomputable section

variable {L X I : Type} [Fintype I] [DecidableEq I] [TopologicalSpace X]
    [TopologicalSpace L]
abbrev Path (L X : Type) := ℤ → L × X

def mask (v : X → I → ℝ) (x : X) : Finset I := Finset.univ.filter (fun i => 0 < v x i)
omit [DecidableEq I] [TopologicalSpace X] in
@[simp] lemma in_mask (v : X → I → ℝ) (x : X) (i : I) :
    i ∈ mask v x ↔ 0 < v x i := by simp [mask]

def hit (v : X → I → ℝ) (S : Finset I) : Set (Path L X) := {z | mask v (z 0).2 = S}
def face (v : X → I → ℝ) (S : Finset I) : Set (Path L X) := {z | mask v (z 0).2 ⊂ S}

variable {B : L → Matrix I I ℝ} {v : X → I → ℝ}

lemma closed_sub (hv : Continuous v) (S : Finset I) :
    IsClosed {p : Path L X | mask v (p 0).2 ⊆ S} := by
  have eq : {p : Path L X | mask v (p 0).2 ⊆ S} =
      ⋂ i ∉ S, {p : Path L X | v (p 0).2 i ≤ 0} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,Finset.subset_iff,in_mask]
    exact ⟨fun h i hi => le_of_not_gt (fun e => hi (h e)),fun h i hi => Classical.byContradiction fun e => hi.not_ge (h i e)⟩
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le
    ((continuous_apply i).comp (hv.comp (continuous_snd.comp (continuous_apply 0)))) continuous_const

lemma closed_face (hv : Continuous v) (S : Finset I) : IsClosed (face (L:=L) v S) := by
  have e : face (L:=L) v S = ⋃ T : Finset I, ⋃ (_ : T ⊂ S),
      {p : Path L X | mask v (p 0).2 ⊆ T} := by
    ext p
    simp only [face,mem_iUnion,mem_ofPred_eq]
    exact ⟨fun h => ⟨_,h,Finset.Subset.refl _⟩,
      fun ⟨T,h,e⟩ => ⟨fun _ h' => h.1 (e h'),fun r => h.2 (fun _ h' => e (r h'))⟩⟩
  rw [e]
  exact isClosed_iUnion_of_finite (fun T => isClosed_iUnion_of_finite fun _ => closed_sub hv T)

variable [MeasurableSpace (Path L X)] [BorelSpace (Path L X)]

lemma measurable_hit (hv : Continuous v) (S : Finset I) : MeasurableSet (hit (L:=L) v S) := by
  have eq : hit (L:=L) v S = {p : Path L X | mask v (p 0).2 ⊆ S} \ face v S := by
    ext p
    simp only [hit,face,mem_ofPred_eq,Set.mem_sdiff]
    exact ⟨fun h => by rw [h]; simp,fun ⟨h,h'⟩ =>
      Finset.Subset.antisymm h (Classical.byContradiction fun e => h' ⟨h,e⟩)⟩
  rw [eq]
  exact (closed_sub hv S).measurableSet.diff (closed_face hv S).measurableSet

def law (B : L → Matrix I I ℝ) (v : X → I → ℝ) (μ : ProbabilityMeasure (Path L X)) :=
  (∀ t, MeasurePreserving (shiftPath t) μ.toMeasure μ.toMeasure) ∧
  ∀ᵐ p ∂μ.toMeasure, ∀ t : ℤ, B (p t).1 *ᵥ v (p t).2 = v (p (t+1)).2

theorem minimal (hv : Continuous v) (μ : ProbabilityMeasure (Path L X)) (h : law B v μ) :
    ∃ (ν : ProbabilityMeasure (Path L X)) (S : Finset I), law B v ν ∧
      ν.toMeasure (hit v S) ≠ 0 ∧
      ∀ ρ, law B v ρ → ρ.toMeasure (face v S) = 0 := by
  let P (n : ℕ) := ∃ (ν : ProbabilityMeasure (Path L X)) (S : Finset I), law B v ν ∧
      ν.toMeasure (hit v S) ≠ 0 ∧ S.card = n
  have ex : ∃ n, P n := by
    obtain ⟨S,hS⟩ := positive_piece μ.toMeasure univ (by simp) (hit v)
      (Eventually.of_forall fun z => ⟨mask v (z 0).2,rfl⟩) (measurable_hit hv)
    exact ⟨S.card,μ,S,h,by simpa using hS,rfl⟩
  obtain ⟨ν,S,hν,hS,hn⟩ := Nat.find_spec ex
  refine ⟨ν,S,hν,hS,?_⟩
  intro ρ hρ
  by_contra e
  obtain ⟨T,hT⟩ := positive_piece ρ.toMeasure _ e (hit v)
    (Eventually.of_forall fun z => ⟨mask v (z 0).2,rfl⟩) (measurable_hit hv)
  obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero hT
  have sub : T ⊂ S := (show mask v (z 0).2 = T from hz) ▸ (show mask v (z 0).2 ⊂ S from hz')
  have ht : ρ.toMeasure (hit v T) ≠ 0 := fun r => hT (measure_mono_null inter_subset_left r)
  have le := Nat.find_min' ex (show P T.card from ⟨ρ,T,hρ,ht,rfl⟩)
  exact (Finset.card_lt_card sub).not_ge (hn.le.trans le)

end
end Persistence
