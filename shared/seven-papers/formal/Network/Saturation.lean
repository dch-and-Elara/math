import Network.SaturationLocal
import Network.SaturationImages
import Network.SaturationDensity
import Network.SaturationLusin
import Network.FormatFanoTame

namespace Network

open Set MeasureTheory

/-- The measure facts for the actual finite-dimensional spaces used by the acyclic inverse. -/
theorem saturationMeasure {s : ℕ} (A : Finset (Fin s)) (d b : ℕ) : FormatSaturationMeasure A d b where
  lusin _ _ hE hvol hm := saturation_lusin hE hvol hm
  density := saturation_density
  criticalImage := saturation_critical_image
  lowerImage := saturation_lower_image

variable {s d b : ℕ} {S : SideInfo s}

/-- Exactness on a positive Lebesgue-measure set forces the acyclic width bound.
At equality there is an ordinary real-linear code of that width. Local regularity
is required only on each receiver's actual input tuples from the success set. -/
theorem format_acyclic_saturation_on_reached (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
    (rank : Fin s → ℕ) (hrank : ∀ i ∈ A, ∀ j : S i, j.val ∈ A → rank j < rank i)
    (hm : Measurable f.send) (E : Set (SaturationRaw s d)) (hE : MeasurableSet E)
    (hvol : volume E ≠ 0) (hex : ∀ x ∈ E, ∀ i, f.decode i (saturationInput f i x) = x i)
    (hloc : ∀ i, LocallyLipschitzOn (saturationInput f i '' E) (f.decode i)) :
    A.card*d ≤ b ∧ (b = A.card*d → ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g) :=
  format_acyclic_saturation_reached f A rank hrank hm (saturationMeasure A d b) E hE hvol hex hloc

/-- Ambient locally Lipschitz decoders give the same saturation bound and linear code. -/
theorem format_acyclic_saturation_locallyLipschitz (f : IndexCode S d b ℝ ℝ) (A : Finset (Fin s))
    (rank : Fin s → ℕ) (hrank : ∀ i ∈ A, ∀ j : S i, j.val ∈ A → rank j < rank i)
    (hm : Measurable f.send) (E : Set (SaturationRaw s d)) (hE : MeasurableSet E)
    (hvol : volume E ≠ 0) (hex : ∀ x ∈ E, ∀ i, f.decode i (saturationInput f i x) = x i)
    (hloc : ∀ i, LocallyLipschitz (f.decode i)) :
    A.card*d ≤ b ∧ (b = A.card*d → ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g) :=
  format_acyclic_saturation_local f A rank hrank hm (saturationMeasure A d b) E hE hvol hex hloc

/-- The Fano obstruction on the same iid uniform source, with local ambient gains. -/
theorem format_fano_uniform_local_exact_strict (q d b : ℕ) (hq : 0 < q) (hd : 0 < d)
    (f : IndexCode (fanoIndex q) d b ℝ ℝ) (hm : Measurable f.send)
    (hloc : ∀ i, LocallyLipschitz (f.decode i))
    (hwin : (iidSource formatUnitUniform (fun _ : Fin (7^q) => d))
      {x | ∀ i, f.decode i (saturationInput f i x) = x i} ≠ 0) : 3^q*d < b := by
  let E : Set (SaturationRaw (7^q) d) := {x | ∀ i, f.decode i (saturationInput f i x) = x i}
  have hE : MeasurableSet E := by
    have he : E = ⋂ i, {x | f.decode i (saturationInput f i x) = x i} := by ext x; simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((hloc i).continuous.measurable.comp (measurable_saturationInput f hm i)) (measurable_pi_apply i)
  obtain ⟨K,g,L,hKE,_,hK,hsend,hgain,hagree⟩ :=
    saturation_decoder_patch f hm hE hwin (fun i => (hloc i).locallyLipschitzOn)
  refine format_fano_uniform_exact_strict q d b hq hd g (hsend.symm ▸ hm) hgain
    (saturationMeasure (formatFanoAcyclic q) d b) ?_
  intro hzero
  apply hK
  refine measure_mono_null (t := {x | ∀ i, g.decode i (g.send x,fun j => x j) = x i}) ?_ hzero
  intro x hx i
  change g.decode i (saturationInput g i x) = x i
  have hport : saturationInput g i x = saturationInput f i x := by simp only [saturationInput,hsend]
  rw [hport,hagree x hx i]
  exact hKE hx i

#print axioms Network.format_acyclic_saturation_on_reached
#print axioms Network.format_acyclic_saturation_locallyLipschitz
#print axioms Network.format_fano_uniform_local_exact_strict

end Network
