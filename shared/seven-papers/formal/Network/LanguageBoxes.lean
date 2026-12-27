import Network.LanguageJoint
import Network.FormatErrorFloor

namespace Network.Language
open Set Filter MeasureTheory
open scoped _root_.Topology NNReal
noncomputable section

variable {s n : ℕ} (G : Topology s n) (L : SourceLayout G) {d : Fin s → ℕ} {b : Fin n → ℕ}
abbrev Tuples (d : Fin s → ℕ) (b : Fin n → ℕ) := (i : Fin s) → Space G L d b i
abbrev Port (d : Fin s → ℕ) (b : Fin n → ℕ) :=
  Inputs G (fun i => Block (d i)) (fun v => Block (outputDim G d b v))

def atPort (f : Analog G d b) (z : Tuples G L d b) (v : Fin n) :=
  ports G v (fun i => (z i).1) (formatGraphRun G L f z)

variable {G L} {B : (v : Fin n) → Set (Port G d b v)} {gain : Fin n → ℝ≥0}
  {f : Analog G d b} {F : ℕ → Analog G d b}

theorem reached (closed : ∀ v, IsClosed (B v))
    (lip : ∀ v, L.origin v = none → LipschitzOnWith (gain v) (f v) (B v))
    (con : ∀ v, L.origin v = none →
      TendstoUniformlyOn (fun k => F k v) (f v) atTop (B v))
    (z : Tuples G L d b) (inside : ∀ k v, atPort G L (F k) z v ∈ B v)
    (v : Fin n) :
    atPort G L f z v ∈ B v ∧ Tendsto (fun k => formatGraphRun G L (F k) z v)
      atTop (𝓝 (formatGraphRun G L f z v)) := by
  have pt : Tendsto (fun k => atPort G L (F k) z v) atTop (𝓝 (atPort G L f z v)) := by
    exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i : G.incoming v =>
      (reached closed lip con z inside i.val).2)
  have hm := (closed v).mem_of_tendsto pt (Eventually.of_forall fun k => inside k v)
  refine ⟨hm,?_⟩
  by_cases h : L.origin v = none
  · have he (g : Analog G d b) : formatGraphRun G L g z v = g v (atPort G L g z v) := by
      rw [formatGraphRun,dite_eq_left h]; rfl
    simp only [he]
    exact (con v h).tendsto_comp ((lip v h).continuousOn _ hm)
      (tendsto_nhdsWithin_iff.mpr ⟨pt,Eventually.of_forall (fun k => inside k v)⟩)
  · have he (g : Analog G d b) : formatGraphRun G L g z v = formatGraphRun G L f z v := by
      rw [formatGraphRun,dite_eq_right h,formatGraphRun,dite_eq_right h]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (he _).symm)
termination_by v.val
decreasing_by exact G.earlier v i i.property

variable {X : Type} [TopologicalSpace X] {embed : X → Tuples G L d b}

theorem continuous_run (hem : Continuous embed)
    (lip : ∀ v, L.origin v = none → LipschitzOnWith (gain v) (f v) (B v))
    (inside : ∀ x v, atPort G L f (embed x) v ∈ B v) (v : Fin n) :
    Continuous fun x => formatGraphRun G L f (embed x) v := by
  by_cases h : L.origin v = none
  · have hp : Continuous (fun x => atPort G L f (embed x) v) := by
      exact (continuous_pi fun i : G.raw v => ((continuous_apply i.val).comp hem).fst).prodMk
        (continuous_pi fun i : G.incoming v => continuous_run hem lip inside i.val)
    have he (x : X) : formatGraphRun G L f (embed x) v = f v (atPort G L f (embed x) v) := by
      rw [formatGraphRun,dite_eq_left h]; rfl
    simp only [he]
    exact (lip v h).continuousOn.comp_continuous hp (fun x => inside x v)
  · let j := Option.ne_none_iff_exists'.mp h
    have he (x : X) : formatGraphRun G L f (embed x) v = (embed x j.choose).2 ⟨v,j.choose_spec⟩ := by
      rw [formatGraphRun,dite_eq_right h]
    simp only [he]
    exact (continuous_apply _).comp ((continuous_apply _).comp hem).snd
termination_by v.val
decreasing_by exact G.earlier v i i.property

theorem continuous_loss (hem : Continuous embed)
    (lip : ∀ v, L.origin v = none → LipschitzOnWith (gain v) (f v) (B v))
    (inside : ∀ x v, atPort G L f (embed x) v ∈ B v) :
    Continuous fun x => formatGraphLoss G L f (embed x) := by
  apply continuous_finsetSum
  intro v _
  apply Continuous.pow
  apply Continuous.norm
  classical
  by_cases h : ∃ i, G.demand v = some i
  · simp only [formatGraphResidual,dite_eq_left h]
    apply (continuous_run hem lip inside v).sub
    unfold wanted
    exact continuous_pi fun _ => (continuous_apply _).comp ((continuous_apply _).comp hem).fst
  · simp only [formatGraphResidual,dite_eq_right h]
    exact continuous_const

end
#print axioms reached
#print axioms continuous_loss
end Network.Language
