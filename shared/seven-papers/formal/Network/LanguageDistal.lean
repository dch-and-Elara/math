import Network.LanguageMass
import Network.LanguageJoint

namespace Network.Language
open Set MeasureTheory
noncomputable section

variable {s n m : ℕ} (D : FormatDefinability)

def Joint {X : Type} (E : Block m → Set X) :=
  D.Rel {w : Block m × X | w.2 ∈ E w.1}

/-- Chernikov–Starchenko, Corollary 4.6, specialized to finite uniform
marginals. The formulas for the rectangles are fixed *before* the
parameters of the relation, the supports and the encoder values. -/
def Density (X : Fin s → Type) [∀ i, MeasurableSpace (X i)] : Prop :=
  ∀ (m : ℕ) (R : Block m → Set ((i : Fin s) → X i)), Joint D R →
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∃ (r : Fin s → ℕ) (E : (i : Fin s) → Block (r i) → Set (X i)), (∀ i, Joint D (E i)) ∧
        ∀ (θ : Block m) (A : (i : Fin s) → Finset (X i)), (∀ i, (A i).Nonempty) →
          η < (Measure.pi fun i => Measure.uniformOfFinset (A i)).real (R θ) →
          ∃ u : ∀ i, Block (r i), univ.pi (fun i => E i (u i)) ⊆ R θ ∧
            ∀ i, δ ≤ (Measure.uniformOfFinset (A i)).real (E i (u i))

variable (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ} (L : SourceLayout G)

/-- O-minimal dimension, projection, choice and regularity, expressed on
the fixed finite-dimensional Euclidean coordinate spaces. -/
structure Cells (d : Fin s → ℕ) (b : Fin n → ℕ) where
  dim : ∀ i, Dimensions (d i)
  fibers : ∀ i, Uniform (dim i)
  cell : FormatCellTheory (Space G L d b)
  geometry : ∀ {m : ℕ} (f : Block m → Analog G d b), Fixed G L D f →
    ∀ θ, FormatProjectionTheory G L (f θ) cell
  proj : ∀ i {k : ℕ} {E : Block k → Set (Space G L d b i)}, Joint D E →
    (fibers i).family id (fun t => Prod.fst '' E t)
  thin : ∀ i {k : ℕ} {E : Block k → Set (Space G L d b i)}, Joint D E → ∀ t,
    interior (Prod.fst '' E t) = ∅ → (dim i).productDim id (Prod.fst '' E t) < d i
  choice : ∀ (i : Fin s) {E : Set (Space G L d b i)}, D.Rel E →
    ∀ {m : ℕ} (f : Block m → Analog G d b) (h : Fixed G L D f) (θ : Block m),
    (interior (Prod.fst '' E)).Nonempty →
    ∃ g, (geometry f h θ).Section i g ∧ ∀ x ∈ interior (Prod.fst '' E), (x,g x) ∈ E
  specialize : ∀ i {k : ℕ} {E : Block k → Set (Space G L d b i)}, Joint D E → ∀ t, D.Rel (E t)

variable {D G L}
theorem Cells.bound (C : Cells D G L d b) (i : Fin s)
    {E : Block m → Set (Space G L d b i)} (h : Joint D E) :
    ∃ N : ℕ, ∀ t, interior (Prod.fst '' E t) = ∅ → Small N (Prod.fst '' E t) := by
  obtain ⟨N,hn⟩ := (C.fibers i).uniform_small (C.proj i h)
  exact ⟨N,fun t ht => hn t (C.thin i h t ht)⟩

theorem threshold (d N : Fin s → ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ a : ℕ, B ≤ a → ∀ i, (d i:ℝ)*((N i:ℝ)/a) < δ := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((∑ i, (d i:ℝ)*(N i:ℝ))/δ)
  refine ⟨b+1,fun a ha i => ?_⟩
  have pos : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  rw [← mul_div_assoc,div_lt_iff₀ pos,mul_comm δ]
  have e := (div_lt_iff₀ hδ).mp (hb.trans_le (show (b:ℝ) ≤ a by exact_mod_cast (by omega : b ≤ a)))
  exact lt_of_le_of_lt (Finset.single_le_sum (f:=fun j => (d j:ℝ)*(N j:ℝ))
    (fun _ _ => by positivity) (Finset.mem_univ i)) e

end
#print axioms Cells.bound
#print axioms threshold
end Network.Language
