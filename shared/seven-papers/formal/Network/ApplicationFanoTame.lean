import Network.CurveLanguages
import Network.LanguageSyntax
import Network.FormatFanoTame

namespace Network

open Set MeasureTheory
open scoped _root_.Topology

/-- General dimension interfaces for scalar and grouped finite real
    coordinates in the same language. The fields do not depend on a code,
    probability law, or graph. -/
structure ApplicationFanoDimensions (L : CurveOminimal) where
  scalar : (d : ℕ) → FormatFiberTheory (fun _ : Fin d => ℝ)
  finiteUnary : ∀ d i A, (scalar d).localDef i A → (scalar d).localDim i A < 1 → A.Finite
  blocks : ∀ s d : ℕ, FormatFiberTheory (fun _ : Fin s => Block d)
  blockLocal : ∀ s d i A, (blocks s d).localDef i A → (blocks s d).localDim i A < d →
    (scalar d).productDef id A ∧ (scalar d).productDim id A < d
  blockProduct : ∀ {s d} {A : Set (Fin s → Block d)}, L.code.Rel A →
    (blocks s d).productDef id A ∧
    (interior A = ∅ → (blocks s d).productDim id A < ∑ _ : Fin s, (d : ℤ))

private theorem application_fano_uniform_thin_null (L : CurveOminimal)
    (T : ApplicationFanoDimensions L) {s d : ℕ} {A : Set (Fin s → Block d)}
    (hA : L.code.Rel A) (hthin : interior A = ∅) :
    iidSource formatUnitUniform (fun _ : Fin s => d) A = 0 := by
  have hu : NullSingletonClass formatUnitUniform :=
    inferInstanceAs (NullSingletonClass ((volume : Measure ℝ).restrict (Icc 0 1)))
  obtain ⟨hdef,hdim⟩ := T.blockProduct hA
  have hsmall := format_small_of_dimension (T.blocks s d) (fun _ => univ) (fun _ => d)
    id hdef (fun _ _ _ _ => mem_univ _) (hdim hthin)
  apply format_small_null (fun _ : Fin s => Measure.pi (fun _ : Fin d => formatUnitUniform)) _ _ hsmall
  intro i E hE
  obtain ⟨hdefE,hdimE⟩ := T.blockLocal s d i E hE.2.1 hE.2.2
  exact format_atomless_iid_null (T.scalar d) (T.finiteUnary d) formatUnitUniform hdefE hdimE

/-- The actual Fano broadcast has positive simultaneous exact success.
    Definable decoder graphs are the only map regularity required from it. -/
theorem application_fano_positive_tame_width (L : CurveOminimal) (T : ApplicationFanoDimensions L)
    {q d b : ℕ} (f : IndexCode (fanoIndex q) d b ℝ ℝ)
    (hf : ∀ i, L.code.Map (f.decode i))
    (hwin : (iidSource formatUnitUniform (fun _ : Fin (7^q) => d))
      {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i} ≠ 0) :
    ((58:ℝ)/19)^q*d ≤ b := by
  let D : FormatCentralDecoder (fanoIndex q) (fun _ => d) b := ⟨f.decode⟩
  let P := Prod.fst '' FormatCentralFeasible D
  have hP : L.code.Rel P := L.project (format_central_feasible_definable L.code D hf)
  have hI : (interior P).Nonempty := by
    by_contra! h
    apply hwin
    apply measure_mono_null _ (application_fano_uniform_thin_null L T hP h)
    intro x hx
    exact ⟨(x,f.send x),hx,rfl⟩
  obtain ⟨g,hg⟩ := curve_linear_of_feasible_interior L D hf hI
  obtain ⟨G,hG⟩ := format_unnumber_linear_code (fanoNumbering q) g hg
  exact fanoPower_linear_width_lower q G hG

/-- The formula-level entry point for actual receivers in one fixed
    interpreted real language, allowing parameters in their formulas. -/
theorem application_fano_positive_program_width (L : CurveOminimal) (T : ApplicationFanoDimensions L)
    {signature : Language.Signature} (M : Language.Interprets signature L.code)
    {q d b : ℕ} (f : IndexCode (fanoIndex q) d b ℝ ℝ)
    (hf : ∀ i, Language.Formula signature
      {z : FormatCentralPorts (fanoIndex q) (fun _ => d) b i × Block d | f.decode i z.1 = z.2})
    (hwin : (iidSource formatUnitUniform (fun _ : Fin (7^q) => d))
      {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i} ≠ 0) :
    ((58:ℝ)/19)^q*d ≤ b :=
  application_fano_positive_tame_width L T f (fun i => M.graph (Language.interpret M (hf i))) hwin

#print axioms Network.application_fano_positive_tame_width
#print axioms Network.application_fano_positive_program_width

end Network
