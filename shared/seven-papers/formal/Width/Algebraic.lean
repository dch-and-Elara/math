import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open MeasureTheory Set Filter
open scoped Topology

namespace Width

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- Polynomials vanishing almost everywhere on the specified event. -/
def essentialIdeal (μ : Measure Ω) (x : Ω → I → ℝ) (E : Set Ω) :
    Ideal (MvPolynomial I ℝ) where
  carrier := {p | ∀ᵐ z ∂μ.restrict E, MvPolynomial.eval (x z) p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change ∀ᵐ z ∂μ.restrict E, MvPolynomial.eval (x z) (p+q) = 0
    filter_upwards [hp,hq] with z h₁ h₂ using by simp [h₁,h₂]
  smul_mem' := by
    intro p q hq
    change ∀ᵐ z ∂μ.restrict E, MvPolynomial.eval (x z) (p•q) = 0
    filter_upwards [hq] with z hz using by simp [hz, smul_eq_mul]

theorem essentialIdeal_anti (μ : Measure Ω) (x : Ω → I → ℝ)
    {E F : Set Ω} (h : F ⊆ E) : essentialIdeal μ x E ≤ essentialIdeal μ x F := by
  intro p hp
  exact ae_restrict_of_ae_restrict_of_subset h hp

def zeros (J : Ideal (MvPolynomial I ℝ)) : Set (I → ℝ) :=
  {x | ∀ p ∈ J, MvPolynomial.eval x p = 0}

theorem ae_mem_zeros_essential [Finite I] (μ : Measure Ω) (x : Ω → I → ℝ) (E : Set Ω) :
    ∀ᵐ z ∂μ.restrict E, x z ∈ zeros (essentialIdeal μ x E) := by
  let J := essentialIdeal μ x E
  obtain ⟨G,hG⟩ := (IsNoetherian.noetherian J : J.FG)
  have ha : ∀ p ∈ G, ∀ᵐ z ∂μ.restrict E, MvPolynomial.eval (x z) p = 0 := by
    intro p hp
    have hp' : p ∈ J := by rw [← hG]; exact Submodule.subset_span hp
    exact hp'
  have hb := (eventually_all_finset G).2 ha
  filter_upwards [hb] with z hz
  change J ≤ RingHom.ker (MvPolynomial.eval (x z))
  rw [← hG]
  exact Submodule.span_le.mpr hz

/-- Noetherianity selects a positive event whose essential ideal is
    unchanged by further positive measurable restrictions. -/
theorem essentialIdeal_stable_event [Finite I] (μ : Measure Ω) (x : Ω → I → ℝ)
    {O : Set Ω} (hO : MeasurableSet O) (hμ : μ O ≠ 0) :
    ∃ E ⊆ O, MeasurableSet E ∧ μ E ≠ 0 ∧
      ∀ F ⊆ E, MeasurableSet F → μ F ≠ 0 → essentialIdeal μ x F = essentialIdeal μ x E := by
  let ev := {E : Set Ω | E ⊆ O ∧ MeasurableSet E ∧ μ E ≠ 0}
  let J := essentialIdeal μ x
  have hOev : O ∈ ev := ⟨Subset.rfl,hO,hμ⟩
  have hJ : (J '' ev).Nonempty := ⟨J O, Set.mem_image_of_mem J hOev⟩
  obtain ⟨_,⟨E,hE,rfl⟩,hmax⟩ := wellFounded_gt.has_min (J '' ev) hJ
  refine ⟨E,hE.1,hE.2.1,hE.2.2,?_⟩
  intro F hF hFm hFμ
  apply le_antisymm _ (essentialIdeal_anti μ x hF)
  have hh := hmax (J F) ⟨F,⟨hF.trans hE.1,hFm,hFμ⟩,rfl⟩
  exact (not_lt_iff_le_imp_ge.mp hh) (essentialIdeal_anti μ x hF)

theorem essential_nonzero_ae [Countable I] (μ : Measure Ω) (x : Ω → I → ℝ) (hx : Measurable x)
    {E : Set Ω} (hE : MeasurableSet E)
    (hstable : ∀ F ⊆ E, MeasurableSet F → μ F ≠ 0 →
      essentialIdeal μ x F = essentialIdeal μ x E)
    {p : MvPolynomial I ℝ} (hp : p ∉ essentialIdeal μ x E) :
    ∀ᵐ z ∂μ.restrict E, MvPolynomial.eval (x z) p ≠ 0 := by
  let F := {z | MvPolynomial.eval (x z) p = 0} ∩ E
  have hF : MeasurableSet F :=
    ((p.continuous_eval.measurable.comp hx) measurableSet_eq).inter hE
  have hμF : μ F = 0 := by
    by_contra hne
    have hm : p ∈ essentialIdeal μ x F := by
      apply (ae_restrict_iff' hF).2
      exact Eventually.of_forall (fun _ hz => hz.1)
    exact hp ((hstable F inter_subset_right hF hne) ▸ hm)
  rw [ae_iff]
  simpa [Measure.restrict_apply' hE, F]

/-- A return on a positive event preserving the essential ideal extends to
    its entire algebraic zero set, by polynomial substitution. -/
theorem polynomial_return_preserves_zeros [Finite I] (μ : Measure Ω) (x : Ω → I → ℝ)
    {E F : Set Ω} (he : essentialIdeal μ x F = essentialIdeal μ x E)
    (P : I → MvPolynomial I ℝ)
    (hreturn : ∀ᵐ z ∂μ.restrict F,
      (fun i => MvPolynomial.eval (x z) (P i)) ∈ zeros (essentialIdeal μ x E)) :
    ∀ y ∈ zeros (essentialIdeal μ x E),
      (fun i => MvPolynomial.eval y (P i)) ∈ zeros (essentialIdeal μ x E) := by
  intro y hy p hp
  have hcomp (v : I → ℝ) :
      MvPolynomial.eval v (MvPolynomial.aeval P p) =
        MvPolynomial.eval (fun i => MvPolynomial.eval v (P i)) p := by
    exact MvPolynomial.comp_aeval_apply P (MvPolynomial.aeval v) p
  have hmp : MvPolynomial.aeval P p ∈ essentialIdeal μ x F := by
    show ∀ᵐ z ∂μ.restrict F, _
    filter_upwards [hreturn] with z hz
    rw [hcomp]
    exact hz p hp
  rw [he] at hmp
  exact (hcomp y).symm ▸ hy _ hmp

/-- A finite sign description is locally constant on the essential algebraic
    set, at a point avoiding the nonidentically zero tests. -/
theorem local_sign_patch (J : Ideal (MvPolynomial I ℝ))
    (tests : Finset (MvPolynomial I ℝ)) (x : I → ℝ)
    (hx : ∀ p ∈ tests, p ∉ J → MvPolynomial.eval x p ≠ 0)
    (S : Set (I → ℝ))
    (hdesc : ∀ y, (∀ p ∈ tests, (MvPolynomial.eval y p = 0 ↔ MvPolynomial.eval x p = 0) ∧
      (0 < MvPolynomial.eval y p ↔ 0 < MvPolynomial.eval x p)) → y ∈ S) :
    ∀ᶠ y in 𝓝 x, y ∈ zeros J → y ∈ S := by
  classical
  by_cases hJ : x ∈ zeros J
  · have htests : ∀ p ∈ tests, ∀ᶠ y in 𝓝 x, y ∈ zeros J →
        (MvPolynomial.eval y p = 0 ↔ MvPolynomial.eval x p = 0) ∧
        (0 < MvPolynomial.eval y p ↔ 0 < MvPolynomial.eval x p) := by
      intro p hp
      by_cases hj : p ∈ J
      · exact Eventually.of_forall (fun y hy => by simp [hy p hj,hJ p hj])
      · rcases lt_or_gt_of_ne (hx p hp hj) with hneg | hpos
        · filter_upwards [p.continuous_eval.continuousAt.eventually_lt continuousAt_const hneg] with y hy _
          simp [hy.ne,hneg.ne,not_lt_of_ge hy.le,not_lt_of_ge hneg.le]
        · filter_upwards [continuousAt_const.eventually_lt p.continuous_eval.continuousAt hpos] with y hy _
          simp [hy.ne',hpos.ne',hy,hpos]
    filter_upwards [(eventually_all_finset tests).2 htests] with y hy hyJ
    exact hdesc y (fun p hp => hy p hp hyJ)
  · have hz : IsClosed (zeros J) := by
      rw [show zeros J = ⋂ p : J, {y | MvPolynomial.eval y p.val = 0} by ext; simp [zeros]]
      exact isClosed_iInter (fun p => isClosed_eq p.val.continuous_eval continuous_const)
    filter_upwards [hz.isOpen_compl.mem_nhds hJ] with y hy hyJ
    exact (hy hyJ).elim





/-- The local sign patch can be centered at an essential support point.
    Thus every smaller neighborhood admits a positive-measure start event. -/
theorem essential_localization [Finite I]
    (μ : Measure Ω) (x : Ω → I → ℝ) (hmx : Measurable x)
    {O : Set Ω} (hO : MeasurableSet O) (hμ : μ O ≠ 0)
    (S : Set (I → ℝ)) (hS : ∀ᵐ z ∂μ.restrict O, x z ∈ S)
    (tests : Finset (MvPolynomial I ℝ))
    (hdesc : ∀ u ∈ S, ∀ y,
      (∀ p ∈ tests, (MvPolynomial.eval y p = 0 ↔ MvPolynomial.eval u p = 0) ∧
        (0 < MvPolynomial.eval y p ↔ 0 < MvPolynomial.eval u p)) → y ∈ S) :
    ∃ E ⊆ O, MeasurableSet E ∧ μ E ≠ 0 ∧
      (∀ F ⊆ E, MeasurableSet F → μ F ≠ 0 → essentialIdeal μ x F = essentialIdeal μ x E) ∧
      ∃ u ∈ S, u ∈ x '' E ∧ u ∈ (Measure.map x (μ.restrict E)).support ∧
        u ∈ zeros (essentialIdeal μ x E) ∧
        ∀ᶠ y in 𝓝 u, y ∈ zeros (essentialIdeal μ x E) → y ∈ S := by
  obtain ⟨E,hEO,hE,hEμ,hstable⟩ := essentialIdeal_stable_event μ x hO hμ
  have hsupp : ∀ᵐ z ∂μ.restrict E, x z ∈ (Measure.map x (μ.restrict E)).support := by
    apply (ae_map_iff hmx.aemeasurable Measure.isClosed_support.measurableSet).mp
    exact Measure.support_mem_ae
  have htest : ∀ p ∈ tests, ∀ᵐ z ∂μ.restrict E,
      p ∉ essentialIdeal μ x E → MvPolynomial.eval (x z) p ≠ 0 := by
    intro p _
    by_cases hp : p ∈ essentialIdeal μ x E
    · exact Eventually.of_forall (fun z hn => False.elim (hn hp))
    · exact (essential_nonzero_ae μ x hmx hE hstable hp).mono (fun _ h _ => h)
  have hpoint : ∀ᵐ z ∂μ.restrict E, x z ∈ S ∧ z ∈ E ∧
      x z ∈ (Measure.map x (μ.restrict E)).support ∧ x z ∈ zeros (essentialIdeal μ x E) ∧
      ∀ p ∈ tests, p ∉ essentialIdeal μ x E → MvPolynomial.eval (x z) p ≠ 0 := by
    filter_upwards [
      ae_restrict_of_ae_restrict_of_subset hEO hS, ae_restrict_mem hE, hsupp, ae_mem_zeros_essential μ x E,
      (eventually_all_finset tests).2 htest] with z h₁ hE' h₂ h₃ h₄
    exact ⟨h₁,hE',h₂,h₃,h₄⟩
  let : NeBot (ae (μ.restrict E)) := ae_neBot.mpr (fun h => hEμ (Measure.restrict_eq_zero.mp h))
  obtain ⟨z,h₁,hE',h₂,h₃,h₄⟩ := hpoint.exists
  exact ⟨E,hEO,hE,hEμ,hstable,x z,h₁,⟨z,hE',rfl⟩,h₂,h₃,local_sign_patch _ tests _ h₄ S (hdesc _ h₁)⟩

end Width



