import GeneralSteering.Offers
import Gaussian.Assignment

namespace Journal.GeneralRate

open Journal.Gaussian Journal.GeneralSteering Gaussian.Threshold MeasureTheory Set Filter
open scoped Topology

variable {d N : ℕ}

/-- The disjoint rare source cells of the general witness, with a separate
mass parameter for every label. -/
noncomputable def sourceCell (e : Fin N → Signal d) (σ : ℝ) (m : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    Set (Signal d) :=
  assigned e σ m (observationScale t) i

theorem sourceCell_measurable (e : Fin N → Signal d) (σ : ℝ) (m : Fin N → ℝ) (t : ℝ)
    (i : Fin N) : MeasurableSet (sourceCell e σ m t i) :=
  assigned_measurable e m σ (observationScale t) i

noncomputable def sourceMode (e : Fin N → Signal d) (σ : ℝ) (m : Fin N → ℝ) (t : ℝ)
    (x : Signal d) : Outcome N := by
  classical
  exact if h : ∃ i, x ∈ sourceCell e σ m t i then some h.choose else none

theorem sourceMode_iff (e : Fin N → Signal d) (σ : ℝ) (m : Fin N → ℝ) (t : ℝ)
    (x : Signal d) (i : Fin N) : sourceMode e σ m t x = some i ↔ x ∈ sourceCell e σ m t i := by
  classical
  unfold sourceMode
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun e => e ▸ h.choose_spec, fun hx => ?_⟩
    by_contra hne
    exact (Set.disjoint_left.mp (assigned_disjoint e m σ (observationScale t) hne)) h.choose_spec hx
  next h =>
    simp only [reduceCtorEq, false_iff]
    exact fun hx => h ⟨i, hx⟩

theorem sourceMode_measurable (e : Fin N → Signal d) (σ : ℝ) (m : Fin N → ℝ) (t : ℝ) :
    Measurable (sourceMode e σ m t) := by
  apply measurable_to_countable'
  rintro (_ | i)
  · have he : sourceMode e σ m t ⁻¹' {none} =
        (⋃ j, sourceCell e σ m t j)ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, ← sourceMode_iff]
      cases sourceMode e σ m t x <;> simp
    rw [he]
    exact (MeasurableSet.iUnion (sourceCell_measurable e σ m t)).compl
  · have he : sourceMode e σ m t ⁻¹' {some i} = sourceCell e σ m t i :=
      Set.ext fun x => sourceMode_iff e σ m t x i
    rw [he]
    exact sourceCell_measurable e σ m t i

noncomputable def assignedMass (e : Fin N → Signal d) (σ : ℝ) (m : Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  (sourceLaw d σ).real (sourceCell e σ m t i)

theorem assignedMass_nonneg (e : Fin N → Signal d) (σ : ℝ) (m : Fin N → ℝ)
    (t : ℝ) (i : Fin N) : 0 ≤ assignedMass e σ m t i := measureReal_nonneg

/-- The exact mass of the cells used by the witness has the original
assigned-cell asymptotics, including separate positive parameters mᵢ. -/
theorem assignedMass_limit (e : Fin N → Signal d) {σ : ℝ} (hσ : 1 / 2 < σ)
    (m : Fin N → ℝ) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (i : Fin N) (hm : 0 < m i) :
    Tendsto (fun t => assignedMass e σ m t i / rareMassScale σ t) cheapLimit (𝓝 (m i)) :=
  (assigned_mass_limit e m hσ he hinj i hm).comp observationScale_tendsto

#print axioms sourceMode_measurable
#print axioms assignedMass_limit

end Journal.GeneralRate
