import Network.AlignPadding
import Network.AlignSplit
noncomputable section
namespace Network.Align
open Filter Finset MeasureTheory
open scoped _root_.Topology Classical

/-- Normalized tracial construction. M is the bounded part of the
    affiliated ring. mass is tr(x*x) on M, with arbitrary values off M.
    Only real rectangular blocks of the complex matrices are needed. -/
structure Tracial (X Y : Widths) (m : ℕ → ℕ) where
  R : Type
  [ring : Ring R]
  [top : TopologicalSpace R]
  [haus : T2Space R]
  [topRing : IsTopologicalRing R]
  reg : ∀ x : R, ∃ y, x*y*x=x
  dim : Dimension Rᵐᵒᵖ R
  ω : Ultrafilter ℕ
  free : (ω : Filter ℕ) ≤ atTop
  rep : ∀ i j, Rect (corner X Y i) (corner X Y j) → R
  zero : ∀ i j, rep i j 0 = 0
  mul : ∀ i j k (f : Rect (corner X Y j) (corner X Y k))
      (g : Rect (corner X Y i) (corner X Y j)), Bdd f → Bdd g →
      rep i k (Rect.mul f g) = rep j k f * rep i j g
  sub : ∀ i j (f g : Rect (corner X Y i) (corner X Y j)), Bdd f → Bdd g →
      rep i j (f-g) = rep i j f - rep i j g
  M : Set R
  mass : R → ℝ
  faithful : ∀ x ∈ M, mass x = 0 ↔ x = 0
  ball : ∀ O ∈ 𝓝 (0 : R), ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ M, mass x < δ → x ∈ O
  bounded : ∀ i j (f : Rect (corner X Y i) (corner X Y j)), Bdd f → rep i j f ∈ M
  ultratrace : ∀ i j (f : Rect (corner X Y i) (corner X Y j)), Bdd f →
    Tendsto (fun n => hs (f n) / m n) ω (𝓝 (mass (rep i j f)))
  projection : ∀ i (e : Rect (corner X Y i) (corner X Y i)), (∀ n, Orth (e n)) →
    dim.dim (ideal (rep i i e)) = mass (rep i i e)

attribute [instance] Tracial.ring Tracial.top Tracial.haus Tracial.topRing

def TracialConstruction : Prop := ∀ (X Y : Widths) (m : ℕ → ℕ),
    (∀ n, 0 < m n) → (∀ n, Fintype.card (X.atN n) + Fintype.card (Y.atN n) ≤ m n) →
    Nonempty (Tracial X Y m)

theorem mask_hs (G : Chaos) {I : Type} [Fintype I] (p : I → Prop) :
    hs (mask p) = population p := by
  have hi (i : I) (_ : i ∈ univ) :
      Integrable (fun z : Vec I => (mask p z i)^2) (γ I) := by
    by_cases h : p i
    · simpa [h] using (G.scalar i).1
    · simp [h]
  have he (i : I) : (∫ z : Vec I, (mask p z i)^2 ∂γ I) = if p i then (1:ℝ) else 0 := by
    by_cases h : p i
    · simpa [h,avg] using (G.scalar i).2.1
    · simp [h]
  unfold hs avg sq population size
  rw [integral_finsetSum _ hi]
  simp_rw [he]
  simp [Fintype.card_subtype]

/-- Convert normalized tracial facts to the interface used by the transfer.
    The HS kernel, quantitative neighborhood and mask dimension are consequences. -/
theorem normalized (G : Chaos) (M : TracialConstruction) : NormalizedMatrices := by
  intro X Y m hm hxy
  obtain ⟨A⟩ := M X Y m hm hxy
  refine ⟨{ R := A.R
            reg := A.reg
            dim := A.dim
            split := regular_splits A.reg
            ω := A.ω
            free := A.free
            rep := A.rep
            zero := A.zero
            mul := A.mul
            sub := A.sub
            kernel := ?_
            measure := ?_
            trace := ?_ }⟩
  · intro i j f hf
    have ht := A.ultratrace i j f hf
    rw [← A.faithful _ (A.bounded i j f hf)]
    constructor
    · intro h
      rwa [h] at ht
    · exact fun h => tendsto_nhds_unique ht h
  · intro O ho
    obtain ⟨δ,hδ,h⟩ := A.ball O ho
    refine ⟨δ/2,half_pos hδ,fun i j f hf hsmall => h _ (A.bounded i j f hf) ?_⟩
    apply lt_of_le_of_lt _ (half_lt_self hδ)
    apply le_of_tendsto (A.ultratrace i j f hf)
    filter_upwards [hsmall] with n hn
    exact (div_le_iff₀ (by exact_mod_cast hm n : 0 < (m n : ℝ))).mpr hn
  · intro i p a ha
    rw [A.projection i _ (fun n => mask_orth (p n))]
    have ht := A.ultratrace i i (fun n => mask (p n)) ⟨1,fun n => mask_bound _⟩
    simp_rw [mask_hs G] at ht
    exact tendsto_nhds_unique ht (ha.mono_left A.free)

#print axioms mask_hs
#print axioms normalized
end Network.Align