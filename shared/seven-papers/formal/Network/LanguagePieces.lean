import Network.LanguageSyntax
import Network.FormatTraces

namespace Network.Language
noncomputable section
open Set MeasureTheory

variable {s n : ℕ} (G : Topology s n) (L : SourceLayout G)
  {d : Fin s → ℕ} {b : Fin n → ℕ}
  (enc : ∀ i, Block (d i) → WireBlock G L d b i)

def Wins (g : Analog G d b) : Set (Source d) :=
  {x | ∀ v i (h : G.demand v = some i),
    run G (formatSeparate G L g enc) x v = wanted G h x}

def select (f : ℕ → Analog G d b) (t : Fin n → ℕ) : Analog G d b :=
  fun v => f (t v) v

/-- A piece can be selected at the actual port value. Even the choice of
piece need not be measurable. Source wires retain their own encoders. -/
theorem trace_cover (g : Analog G d b) (f : ℕ → Analog G d b)
    (hp : ∀ v, L.origin v = none → ∀ p, ∃ k, g v p = f k v p) :
    Wins G L enc g ⊆ ⋃ t : Fin n → ℕ, Wins G L enc (select G f t) := by
  intro x hx
  let y := run G (formatSeparate G L g enc) x
  have key (v : Fin n) : ∃ k, L.origin v = none →
      g v (ports G v x y) = f k v (ports G v x y) := by
    by_cases h : L.origin v = none
    · obtain ⟨k,hk⟩ := hp v h (ports G v x y)
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun h' => False.elim (h h')⟩
  choose t ht using key
  refine mem_iUnion.mpr ⟨t,?_⟩
  have he (v : Fin n) : y v = formatSeparate G L (select G f t) enc v (ports G v x y) := by
    change run G (formatSeparate G L g enc) x v = _
    rw [run_ports]
    by_cases h : L.origin v = none
    · simp only [formatSeparate, dite_eq_left h, select]
      exact ht v h
    · simp only [formatSeparate, dite_eq_right h]
      rfl
  intro v i h
  rw [run_unique G _ x y he v]
  exact hx v i h

variable {S : Signature} {D : FormatDefinability} (M : Interprets S D)
  (C : Cells D G L d b) (f : ℕ → Analog G d b)
  (hf : ∀ k, Program S L (fun _ : Block 0 => f k))

def projection (t : Fin n → ℕ) :
    FormatProjectionTheory G L (select G f t) C.cell :=
  C.geometry (fun _ : Block 0 => select G f t)
    (fixed M (fun v hv => hf (t v) v hv)) 0

theorem countable_linear (g : Analog G d b)
    (hp : ∀ v, L.origin v = none → ∀ p, ∃ k, g v p = f k v p)
    (μ : (i : Fin s) → Measure (Block (d i))) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ i, Measurable (enc i))
    (M : Interprets S D) (hf : ∀ k, Program S L (fun _ : Block 0 => f k))
    (coh : Consistent C)
    (small : ∀ i A, (C.dim i).productDef id A → (C.dim i).productDim id A < d i → μ i A = 0)
    (pos : Measure.pi μ (Wins G L enc g) ≠ 0) :
    ∃ l : Linear G d b, Exact G univ (fun v => l v) := by
  by_contra hn
  apply pos
  apply measure_mono_null (trace_cover G L enc g f hp)
  apply measure_iUnion_null
  intro t
  by_contra ht
  refine hn (format_tame_positive_borel G L _ C.cell (projection G L M C f hf t)
    μ enc hm (fun i A h => ?_) ht)
  obtain ⟨hd,hr⟩ := coh (select G f t)
    (fixed M (fun v hv => hf (t v) v hv)) i A h
  exact small i A hd hr

end
#print axioms trace_cover
#print axioms countable_linear
end Network.Language
