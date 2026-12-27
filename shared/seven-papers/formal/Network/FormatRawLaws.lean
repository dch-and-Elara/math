import Network.FormatFiber
import Network.FormatCurveEval
import Mathlib.MeasureTheory.Measure.Support

namespace Network

open Set MeasureTheory
open scoped _root_.Topology

theorem format_small_null {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : Fin n) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P : (i : Fin n) → Set (X i) → Prop) (hμ : ∀ i A, P i A → μ i A = 0)
    {A : Set ((i : Fin n) → X i)} (hA : FormatSmall P A) : Measure.pi μ A = 0 := by
  by_contra hpos
  obtain ⟨i,E,hEm,hE,hwin⟩ := format_small_has_cylinder μ P (Measure.pi μ) le_rfl hA hpos
  apply hwin
  apply measure_mono_null (inter_subset_right)
  exact Measure.pi_eval_preimage_null μ (hμ i E hE)

/-- The one-dimensional o-minimal finiteness property and the dimension
    theorem suffice for the iid atomless raw-source hypothesis. -/
theorem format_atomless_iid_null {n : ℕ} (T : FormatFiberTheory (fun _ : Fin n => ℝ))
    (h₁ : ∀ i A, T.localDef i A → T.localDim i A < 1 → A.Finite)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {A : Set (Block n)} (hA : T.productDef id A) (hr : T.productDim id A < n) :
    Measure.pi (fun _ : Fin n => μ) A = 0 := by
  have hS := format_small_of_dimension T (fun _ => univ) (fun _ => 1) id hA
    (fun _ _ _ _ => mem_univ _) (by simpa using hr)
  exact format_small_null (fun _ : Fin n => μ) _ (fun i E hE => (h₁ i E hE.2.1 hE.2.2).measure_zero μ) hS

/-- Independence preserves essential fullness for an infinite-support
    scalar law even when its atoms have positive total mass. -/
theorem format_infinite_iid_full {n : ℕ} (T : FormatFiberTheory (fun _ : Fin n => ℝ))
    (h₁ : ∀ i A, T.localDef i A → T.localDim i A < 1 → A.Finite)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ E : Set ℝ, E.Finite → μ Eᶜ ≠ 0)
    {A : Set (Block n)} (hA : T.productDef id A) (hr : T.productDim id A < n) :
    Measure.pi (fun _ : Fin n => μ) Aᶜ ≠ 0 := by
  have hS := format_small_of_dimension T (fun _ => univ) (fun _ => 1) id hA
    (fun _ _ _ _ => mem_univ _) (by simpa using hr)
  exact format_small_compl (fun _ : Fin n => μ) _ (fun i E hE => hμ E (h₁ i E hE.2.1 hE.2.2)) hS

theorem format_infinite_support_raw (μ : Measure ℝ) (hμ : μ.support.Infinite) :
    ∀ E : Set ℝ, E.Finite → μ Eᶜ ≠ 0 := by
  intro E hE hz
  exact hμ (hE.subset (Measure.support_subset_of_isClosed hE.isClosed (mem_ae_iff.mpr hz)))

/-- The law of the actual exponential curve vanishes on any thin set
    presented by finitely many polynomial signs. -/
theorem format_curve_sign_null {m : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (μ : Measure ℝ) [NullSingletonClass μ] {K : Set ℝ} (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (F : Finset (MvPolynomial (Fin (m+1)) ℝ)) {A : Set (Block (m+1))}
    (hF : FormatSignConditions F A) (hA : interior A = ∅) :
    (μ.map (formatCurve a)) A = 0 := by
  classical
  let Z (p : {p // p ∈ F.erase 0}) := {x : Block (m+1) | MvPolynomial.eval x p.val = 0}
  apply measure_mono_null (t := ⋃ p, Z p)
  · intro x hx
    obtain ⟨p,hp,hn,hz⟩ := format_sign_zero_cover hF hA x hx
    exact mem_iUnion.mpr ⟨⟨p, Finset.mem_erase.mpr ⟨hn,hp⟩⟩, hz⟩
  · exact measure_iUnion_null fun p => format_curve_pushforward_zero a ha p.val (Finset.mem_erase.mp p.property).1 μ hK hμ

#print axioms Network.format_atomless_iid_null
#print axioms Network.format_infinite_iid_full
#print axioms Network.format_curve_sign_null

end Network
