import Network.FormatCentral

namespace Network

open Set MeasureTheory
open scoped _root_.Topology

variable {s b d : ℕ} {S : SideInfo s} {w : Fin s → ℕ}

/-- Almost-sure success makes the complement of the feasibility projection
    null. Essential fullness excludes that for a projection with empty interior. -/
theorem format_central_sections_ae (f : FormatCentralDecoder S w b)
    (μ : Measure (Source w)) (send : Source w → Block b)
    (hs : ∀ᵐ x ∂μ, (x,send x) ∈ FormatCentralFeasible f)
    (hthin : interior (Prod.fst '' FormatCentralFeasible f) = ∅ →
      μ (Prod.fst '' FormatCentralFeasible f)ᶜ ≠ 0)
    (hchoice : (interior (Prod.fst '' FormatCentralFeasible f)).Nonempty →
      ∃ F : Source w → Block b,
        (∀ x ∈ interior (Prod.fst '' FormatCentralFeasible f), (x,F x) ∈ FormatCentralFeasible f) ∧
        ∀ V : Set (Source w), IsOpen V → V.Nonempty →
          ∃ z ∈ V, FormatRegularPoint (formatIndexTopology S) (formatCentralMap f F) z) :
    ∃ g : FormatHeterogeneousLinear S w b, FormatHeterogeneousExact g := by
  apply format_central_sections_of_interior f _ hchoice
  by_contra! hn
  apply hthin hn
  apply mem_ae_iff.mp
  filter_upwards [hs] with x hx
  exact ⟨(x,send x),hx,rfl⟩

/-- Ordinary real definable projection, choice, and regularity on finite
    Cartesian spaces. The dimension test applies to every definable raw set. -/
structure FormatCentralAEGeometry (D : FormatDefinability) (w : Fin s → ℕ)
    (T : FormatFiberTheory (fun i => Block (w i))) where
  project : ∀ {b} {R : Set (Source w × Block b)}, D.Rel R → D.Rel (Prod.fst '' R)
  rawDef : ∀ {A : Set (Source w)}, D.Rel A → T.productDef id A
  smallOfEmptyInterior : ∀ {A : Set (Source w)}, D.Rel A → interior A = ∅ →
    T.productDim id A < ∑ i, (w i : ℤ)
  choice : ∀ {b} {R : Set (Source w × Block b)}, D.Rel R →
    ∃ F : Source w → Block b, D.Map F ∧ ∀ x ∈ Prod.fst '' R, (x,F x) ∈ R
  regular : ∀ {b} {S : SideInfo s} (f : FormatCentralDecoder S w b)
    (F : Source w → Block b), D.Map F → (∀ i, D.Map (f.decode i)) →
    ∀ V : Set (Source w), IsOpen V → V.Nonempty →
      ∃ x ∈ V, FormatRegularPoint (formatIndexTopology S) (formatCentralMap f F) x

/-- A joint raw law suffices if it is not concentrated on any thin
    definable set. Only the original exactness event involves the given sender. -/
theorem format_central_ae_joint {D : FormatDefinability} {T : FormatFiberTheory (fun i => Block (w i))}
    (H : FormatCentralAEGeometry D w T) (μ : Measure (Source w))
    (hfull : ∀ A : Set (Source w), T.productDef id A → T.productDim id A < ∑ i, (w i : ℤ) → μ Aᶜ ≠ 0)
    (f : FormatCentralDecoder S w b) (hf : ∀ i, D.Map (f.decode i)) (send : Source w → Block b)
    (hs : ∀ᵐ x ∂μ, (x,send x) ∈ FormatCentralFeasible f) :
    ∃ g : FormatHeterogeneousLinear S w b, FormatHeterogeneousExact g := by
  have hrel := format_central_feasible_definable D f hf
  have hp := H.project hrel
  obtain ⟨F,hFD,hF⟩ := H.choice hrel
  exact format_central_sections_ae f μ send hs
    (fun hn => hfull _ (H.rawDef hp) (H.smallOfEmptyInterior hp hn))
    (fun _ => ⟨F,fun x hx => hF x (interior_subset hx),H.regular f F hFD hf⟩)

/-- For independent raw blocks, only the complement of a thin set in
    each marginal needs positive mass. Thin sets may have positive mass. -/
theorem format_central_ae_independent
    {D : FormatDefinability} {T : FormatFiberTheory (fun i => Block (w i))}
    (H : FormatCentralAEGeometry D w T) (μ : (i : Fin s) → Measure (Block (w i)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hfull : ∀ i A, T.localDef i A → T.localDim i A < w i → μ i Aᶜ ≠ 0)
    (f : FormatCentralDecoder S w b) (hf : ∀ i, D.Map (f.decode i)) (send : Source w → Block b)
    (hs : ∀ᵐ x ∂Measure.pi μ, (x,send x) ∈ FormatCentralFeasible f) :
    ∃ g : FormatHeterogeneousLinear S w b, FormatHeterogeneousExact g := by
  apply format_central_ae_joint H (Measure.pi μ) _ f hf send hs
  intro A hA hd
  have hsmall := format_small_of_dimension T (fun _ => univ) w id hA
    (fun _ _ _ _ => mem_univ _) hd
  exact format_small_compl μ _ (fun i E he => hfull i E he.2.1 he.2.2) hsmall

/-- Section 3.1 on the original index instance with equal raw widths and
    actual authorized side groups. -/
theorem format_central_index_ae {D : FormatDefinability} {T : FormatFiberTheory (fun _ : Fin s => Block d)}
    (H : FormatCentralAEGeometry D (fun _ => d) T) (μ : Fin s → Measure (Block d))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hfull : ∀ i A, T.localDef i A → T.localDim i A < d → μ i Aᶜ ≠ 0)
    (f : IndexCode S d b ℝ ℝ) (hf : ∀ i, D.Map (f.decode i))
    (hs : ∀ᵐ x ∂Measure.pi μ, ∀ i, f.decode i (f.send x,fun j => x j) = x i) :
    ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g := by
  let F : FormatCentralDecoder S (fun _ => d) b := ⟨f.decode⟩
  obtain ⟨g,hg⟩ := format_central_ae_independent H μ hfull F hf f.send hs
  exact format_linear_restrict_equal (fun _ => le_rfl) g hg

#print axioms Network.format_central_sections_ae
#print axioms Network.format_central_ae_joint
#print axioms Network.format_central_index_ae

end Network
