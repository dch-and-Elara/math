import Network.LanguageLimits
import Network.LanguageDistal
namespace Network.Language
open Set Filter MeasureTheory
open scoped _root_.Topology NNReal
noncomputable section

variable {s n m : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}

structure Boxes (D : FormatDefinability) (G : Topology s n) (d : Fin s → ℕ) (b : Fin n → ℕ) where
  A : (v : Fin n) → Set (Port G d b v)
  B : (v : Fin n) → Set (Block (outputDim G d b v))
  gain : Fin n → ℝ≥0
  definable : ∀ v, D.Rel (A v)
  domain : ∀ v, IsCompact (A v)
  nonempty : ∀ v, (A v).Nonempty
  range : ∀ v, IsCompact (B v)
  compactness : ∀ v, Ascoli (Port G d b v) (Block (outputDim G d b v))
  limits : ∀ v, CompactGraphs D (Port G d b v) (Block (outputDim G d b v))

variable (U : Boxes D G d b)

def Good (L : SourceLayout G) (f : Analog G d b) : Prop :=
  ∀ v, L.origin v = none →
    LipschitzOnWith (U.gain v) (f v) (U.A v) ∧ MapsTo (f v) (U.A v) (U.B v)

def Converges (L : SourceLayout G) (f : ℕ → Analog G d b) (g : Analog G d b) :=
  ∀ v, L.origin v = none → TendstoUniformlyOn (fun k => f k v) (g v) atTop (U.A v)

theorem subsequence (f : Block m → Analog G d b) (hf : Fixed G L D f) (p : ℕ → Block m)
    (ok : ∀ j, Good U L (f (p j))) :
    ∃ (k : ℕ → ℕ) (g : Analog G d b), StrictMono k ∧
      (∀ v, L.origin v = none → D.Map (g v)) ∧ Good U L g ∧
      Converges U L (fun j => f (p (k j))) g := by
  let P (v : Fin n) (k : ℕ → ℕ) := L.origin v = none →
    ∃ g : Port G d b v → Block (outputDim G d b v), D.Map g ∧ LipschitzOnWith (U.gain v) g (U.A v) ∧
      TendstoUniformlyOn (fun i => f (p (k i)) v) g atTop (U.A v)
  have pick (v : Fin n) (k : ℕ → ℕ) (_ : StrictMono k) : ∃ j, StrictMono j ∧ P v (k ∘ j) := by
    by_cases h : L.origin v = none
    · obtain ⟨j,g,hj,a,c,e⟩ := one_gate (U.compactness v) (U.limits v) _ _
        (U.definable v) (U.domain v) (U.nonempty v) (U.range v) (U.gain v) (fun t => f t v)
        (hf v h) (p ∘ k) (fun i => (ok (k i) v h).1) (fun i => (ok (k i) v h).2)
      exact ⟨j,hj,fun _ => ⟨g,a,c,e⟩⟩
    · exact ⟨id,strictMono_id,fun e => (h e).elim⟩
  have mono (v : Fin n) (k j : ℕ → ℕ) (hj : StrictMono j) (a : P v k) : P v (k ∘ j) := by
    intro h
    obtain ⟨g,hg,l,t⟩ := a h
    exact ⟨g,hg,l,fun u hu => hj.tendsto_atTop.eventually (t u hu)⟩
  obtain ⟨k,hk,w⟩ := diagonal P pick mono
  classical
  let g : Analog G d b := fun v => if h : L.origin v = none then (w v h).choose else f (p 0) v
  have spec (v : Fin n) (h : L.origin v = none) :
      D.Map (g v) ∧ LipschitzOnWith (U.gain v) (g v) (U.A v) ∧
      TendstoUniformlyOn (fun i => f (p (k i)) v) (g v) atTop (U.A v) := by
    simp only [g,dite_eq_left h]
    exact (w v h).choose_spec
  refine ⟨k,g,hk,fun v h => (spec v h).1,?_,fun v h => (spec v h).2.2⟩
  intro v h
  refine ⟨(spec v h).2.1,?_⟩
  intro x hx
  exact (U.range v).isClosed.mem_of_tendsto ((spec v h).2.2.tendsto_at hx)
    (Eventually.of_forall fun i => (ok (k i) v h).2 hx)

theorem at_limit (C : Cells D G L d b) (f : Analog G d b)
    (hf : ∀ v, L.origin v = none → D.Map (f v)) :
    Nonempty (FormatProjectionTheory G L f C.cell) :=
  ⟨C.geometry (fun _ : Block 0 => f) (fun v h => D.comp D.snd (hf v h)) 0⟩

end
#print axioms subsequence
#print axioms at_limit
end Network.Language
