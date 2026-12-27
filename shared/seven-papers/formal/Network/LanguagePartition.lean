import Network.LanguageDistal

namespace Network.Language
open Set MeasureTheory
noncomputable section

variable {s : ℕ} {X : Fin s → Type} [∀ i, MeasurableSpace (X i)]

/-- Arbitrary Boolean combinations of a finite menu of instances.
The number of terms in the Boolean expression itself is unrestricted. -/
def Menu {Y : Type} {m : ℕ} (φ : Block m → Set Y) (E : Set Y) (N : ℝ) : Prop :=
  ∃ A : Finset (Block m), (A.card:ℝ) ≤ N ∧
    ∀ x y, (∀ a ∈ A, x ∈ φ a ↔ y ∈ φ a) → (x ∈ E ↔ y ∈ E)

/-- The exceptional union can include all nonhomogeneous rectangles.
Empty homogeneous pieces may be omitted. Bounds on the number of
rectangles and parameter instances use the same majorant. -/
def Regularity (D : FormatDefinability) (X : Fin s → Type) [∀ i, MeasurableSpace (X i)] : Prop :=
  ∀ (m : ℕ) (R : Block m → Set ((i : Fin s) → X i)), Joint D R →
    ∃ K p : ℝ, 1 ≤ K ∧ 0 ≤ p ∧
      ∃ (r : Fin s → ℕ) (φ : (i : Fin s) → Block (r i) → Set (X i)), (∀ i, Joint D (φ i)) ∧
        ∀ (θ : Block m) (A : (i : Fin s) → Finset (X i)), (∀ i, (A i).Nonempty) →
          ∀ η : ℝ, 0 < η → η ≤ 1 →
          let μ := Measure.pi fun i => Measure.uniformOfFinset (A i)
          ∃ (k : ℕ) (E : Fin k → (i : Fin s) → Set (X i)) (Z : Set ((i : Fin s) → X i)),
            (k:ℝ) ≤ K * η^(-p) ∧
            (∀ j i, MeasurableSet (E j i) ∧ Menu (φ i) (E j i) (K * η^(-p))) ∧
            (∀ j, univ.pi (E j) ⊆ R θ) ∧ μ.real Z ≤ η/2 ∧ R θ ⊆ Z ∪ (⋃ j, univ.pi (E j))

lemma power_share {K p η : ℝ} (hK : 1 ≤ K) (he : 0 < η) {k : ℕ} (hk : 0 < k)
    (hb : (k:ℝ) ≤ K * η^(-p)) :
    1/(2*K)*η^(p+1) ≤ η/2/(k:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp := Real.rpow_pos_of_pos he p
  have hK' : 0 < K := by linarith
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ η/2) hk' hb)
  rw [Real.rpow_add he,Real.rpow_one,Real.rpow_neg he.le]
  apply le_of_eq
  field_simp

theorem large_piece (μ : (i : Fin s) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {η K p : ℝ} (he : 0 < η) (hK : 1 ≤ K)
    (R : Set ((i : Fin s) → X i)) (hR : η ≤ (Measure.pi μ).real R)
    {k : ℕ} (E : Fin k → (i : Fin s) → Set (X i)) (Z : Set ((i : Fin s) → X i))
    (hk : (k:ℝ) ≤ K*η^(-p)) (hm : ∀ j i, MeasurableSet (E j i))
    (hZ : (Measure.pi μ).real Z ≤ η/2) (cover : R ⊆ Z ∪ (⋃ j, univ.pi (E j))) :
    ∃ j, ∀ i, 1/(2*K)*η^(p+1) ≤ (μ i).real (E j i) := by
  have m := hR.trans ((measureReal_mono cover).trans (measureReal_union_le _ _))
  have hu : η/2 ≤ (Measure.pi μ).real (⋃ j, univ.pi (E j)) := by linarith
  have pos : 0 < k := by
    by_contra! hz
    obtain rfl : k = 0 := by omega
    simp at hu
    linarith
  obtain ⟨j,hj⟩ := format_pick_homogeneous_rectangle μ pos E hm hu
  exact ⟨j,fun i => (power_share hK he pos hk).trans (hj i)⟩

end
#print axioms large_piece
end Network.Language
