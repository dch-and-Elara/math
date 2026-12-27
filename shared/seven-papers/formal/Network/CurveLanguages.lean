import Network.CurveLaw
import Network.FormatCentral
import Network.FormatMetadataPieces

namespace Network
open Set MeasureTheory Filter
open scoped _root_.Topology
noncomputable section
set_option maxHeartbeats 750000

def curveRestricted {n : ℕ} (f : Block n → ℝ) (x : Block n) : ℝ := by
  classical
  exact if x ∈ univ.pi (fun _ => Icc (-1:ℝ) 1) then f x else 0

/-- Sets described by the ordered real field and all restricted analytic functions.
Coordinate substitution and one real existential quantifier suffice to flatten terms. -/
inductive CurveAnalyticSet : (n : ℕ) → Set (Block n) → Prop
  | signs {n A} (F : Finset (MvPolynomial (Fin n) ℝ)) : FormatSignConditions F A → CurveAnalyticSet n A
  | restricted {n} (f : Block n → ℝ) :
      AnalyticOnNhd ℝ f (univ.pi fun _ => Icc (-1:ℝ) 1) →
      CurveAnalyticSet (n+1) {z | curveRestricted f (fun i => z i.castSucc) = z (Fin.last n)}
  | coords {n k A} (j : Fin n → Fin k) : CurveAnalyticSet n A →
      CurveAnalyticSet k ((fun x i => x (j i)) ⁻¹' A)
  | complement {n A} : CurveAnalyticSet n A → CurveAnalyticSet n Aᶜ
  | inter {n A B} : CurveAnalyticSet n A → CurveAnalyticSet n B → CurveAnalyticSet n (A ∩ B)
  | project {n A} : CurveAnalyticSet (n+1) A → CurveAnalyticSet n ((fun x i => x i.castSucc) '' A)

/-- General finite-dimensional definable choice, smooth cell decomposition
and the constant-rank fibre theorem in one fixed o-minimal real expansion. -/
structure CurveOminimal where
  code : FormatDefinability
  preimage : ∀ {X Y : Type} {f : X → Y} {A : Set Y}, code.Map f → code.Rel A → code.Rel (f ⁻¹' A)
  project : ∀ {X Y : Type} {A : Set (X × Y)}, code.Rel A → code.Rel (Prod.fst '' A)
  linear : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y], ∀ f : X →ₗ[ℝ] Y, code.Map (fun x => f x)
  borelRel : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X}, code.Rel A → MeasurableSet A
  borelMap : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y}, code.Map f → Measurable f
  choice : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {A : Set (X × Y)}, code.Rel A →
    ∃ f : X → Y, code.Map f ∧ ∀ x ∈ Prod.fst '' A, (x,f x) ∈ A
  smoothFibres : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {f : X → Y}, code.Map f → ∃ U : Set X, IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x ∧ FormatFiberTangents f (fderiv ℝ f x) x

structure CurveSemialgebraic where
  geom : CurveOminimal
  signs : ∀ {d} {A : Set (Block d)}, geom.code.Rel A ↔ ∃ F, FormatSignConditions F A
  fibers : ∀ s d : ℕ, FormatFiberTheory (fun _ : Fin s => Block d)
  fiberLocal : ∀ s d (i : Fin s) (A : Set (Block d)), (fibers s d).localDef i A →
    geom.code.Rel A ∧ ((fibers s d).localDim i A < d → interior A = ∅)
  fiberProduct : ∀ s d (A : Set (Fin s → Block d)), geom.code.Rel A →
    (fibers s d).productDef id A ∧
      (interior A = ∅ → (fibers s d).productDim id A < ∑ _ : Fin s, (d : ℤ))

structure CurveRestrictedAnalytic where
  geom : CurveOminimal
  formulas : ∀ {d} {A : Set (Block d)}, geom.code.Rel A ↔ CurveAnalyticSet d A
  scalarGraph : ∀ f : ℝ → ℝ, geom.code.Map f ↔ geom.code.Rel {z : Block 2 | f (z 0) = z 1}
  thinVolume : ∀ {s d} {A : Set (Fin s → Block d)}, geom.code.Rel A → interior A = ∅ → volume A = 0

theorem CurveSemialgebraic.thin_null (L : CurveSemialgebraic) {s m d : ℕ} (a : Fin m → ℝ)
    (ha : LinearIndependent ℚ a) {A : Set (Fin s → Block (d*(m+1)))}
    (hA : L.geom.code.Rel A) (hthin : interior A = ∅) :
    Measure.pi (fun _ : Fin s => curveRawLaw a d) A = 0 := by
  let T := L.fibers s (d*(m+1))
  obtain ⟨hdef,hd⟩ := L.fiberProduct s _ A hA
  have hsmall := format_small_of_dimension T (fun _ => univ) (fun _ => d*(m+1)) id hdef
    (fun _ _ _ _ => mem_univ _) (hd hthin)
  apply format_small_null (fun _ => curveRawLaw a d) _ _ hsmall
  intro i Z hz
  obtain ⟨hZ,hzThin⟩ := L.fiberLocal s _ i Z hz.2.1
  obtain ⟨F,hF⟩ := L.signs.mp hZ
  exact curveRawLaw_sign_null a ha F hF (T.localMeasurable hz.2.1) (hzThin hz.2.2)

theorem CurveRestrictedAnalytic.thin_null (L : CurveRestrictedAnalytic) {s d : ℕ}
    {A : Set (Fin s → Block d)} (hA : L.geom.code.Rel A) (hthin : interior A = ∅) :
    iidSource formatUnitUniform (fun _ : Fin s => d) A = 0 := by
  have hμ : iidSource formatUnitUniform (fun _ : Fin s => d) ≤ volume := by
    unfold iidSource formatUnitUniform
    simp_rw [← Measure.restrict_pi_pi, ← volume_pi]
    exact Measure.restrict_le_self
  exact le_antisymm ((hμ A).trans_eq (L.thinVolume hA hthin)) zero_le

private theorem curve_feasible_graph_definable (L : CurveOminimal) {s d b : ℕ} {S : SideInfo s}
    (D : FormatCentralDecoder S (fun _ => d) b) (hD : ∀ i, L.code.Map (D.decode i)) :
    L.code.Rel (FormatCentralFeasible D) := by
  have he : FormatCentralFeasible D = ⋂ i, {z | D.decode i (z.2,fun j => z.1 j) = z.1 i} := by
    ext z
    simp [FormatCentralFeasible]
  rw [he]
  apply L.code.all
  intro i
  apply L.code.equal
  · exact L.code.comp (L.code.pair L.code.snd (L.code.tuple fun j : S i =>
      L.code.comp L.code.fst (L.code.eval j.val))) (hD i)
  · exact L.code.comp L.code.fst (L.code.eval i)

theorem curve_feasible_definable (L : CurveOminimal) {s d b : ℕ} {S : SideInfo s}
    (D : FormatCentralDecoder S (fun _ => d) b) (hD : ∀ i, L.code.Map (D.decode i)) :
    L.code.Rel (Prod.fst '' FormatCentralFeasible D) :=
  L.project (curve_feasible_graph_definable L D hD)

/-- On an open feasible set, choose a definable sender. The only maps
requiring a smooth fibre chart are its actual tuples of authorized ports. -/
theorem curve_linear_of_feasible_interior (L : CurveOminimal) {s d b : ℕ} {S : SideInfo s}
    (D : FormatCentralDecoder S (fun _ => d) b) (hD : ∀ i, L.code.Map (D.decode i))
    (hi : (interior (Prod.fst '' FormatCentralFeasible D)).Nonempty) :
    ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g := by
  obtain ⟨f,hf,hsect⟩ := L.choice (curve_feasible_graph_definable L D hD)
  let p (i : Fin s) (x : Fin s → Block d) : Block b × ((j : S i) → Block d) := (f x,fun j => x j)
  have hp (i : Fin s) : L.code.Map (p i) := L.code.pair hf (L.code.tuple fun j : S i => L.code.eval j.val)
  obtain ⟨V,hVo,hVd,hV⟩ := L.smoothFibres hf
  choose U hUo hUd hU using fun i => L.smoothFibres (hp i)
  have hUid : Dense (⋂ i, U i) := dense_iInter_of_isOpen hUo hUd
  obtain ⟨x,hx⟩ := (hVd.inter_of_isOpen_left hUid hVo).inter_open_nonempty
    _ isOpen_interior hi
  have hxV := hx.2.1
  have hxU (i : Fin s) := mem_iInter.mp hx.2.2 i
  have hxI := hx.1
  let A (i : Fin s) : (Fin s → Block d) →L[ℝ] Block b × ((j : S i) → Block d) :=
    (fderiv ℝ f x).prod (ContinuousLinearMap.pi fun j : S i => ContinuousLinearMap.proj j.val)
  have hA (i : Fin s) : HasFDerivAt (p i) (A i) x := by
    have hproj (j : S i) : HasFDerivAt (fun y : Fin s → Block d => y j.val)
        (ContinuousLinearMap.proj j.val) x :=
      (ContinuousLinearMap.proj j.val : (Fin s → Block d) →L[ℝ] Block d).hasFDerivAt
    exact (hV x hxV).1.prodMk (hasFDerivAt_pi.mpr hproj)
  have fib (i : Fin s) : FormatFiberTangents (p i) (A i) x := by
    rw [(hA i).fderiv.symm]
    exact (hU i x (hxU i)).2
  have solve (i : Fin s) : ∃ R : (Block b × ((j : S i) → Block d)) →L[ℝ] Block d,
      ∀ u, R (A i u) = u i := by
    apply format_factor_kernel (A i) (ContinuousLinearMap.proj i)
    intro u hu
    obtain ⟨c,hc,hcd,hcp⟩ := fib i u hu
    have hcx : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ interior (Prod.fst '' FormatCentralFeasible D) :=
      hcd.continuousAt.preimage_mem_nhds (hc ▸ isOpen_interior.mem_nhds hxI)
    have he : (fun t => c t i) =ᶠ[𝓝 0] fun _ => x i := by
      filter_upwards [hcp,hcx] with t ht htI
      exact ((hsect _ (interior_subset htI) i).symm.trans
        ((congrArg (D.decode i) ht).trans (hsect _ (interior_subset hxI) i)))
    have hd : HasDerivAt (fun t => c t i) (u i) 0 :=
      ((ContinuousLinearMap.proj i : (Fin s → Block d) →L[ℝ] Block d).hasFDerivAt).comp_hasDerivAt 0 hcd
    exact hd.unique ((hasDerivAt_const (0:ℝ) (x i)).congr_of_eventuallyEq he)
  choose R hR using solve
  exact ⟨⟨(fderiv ℝ f x).toLinearMap,fun i => (R i).toLinearMap⟩,fun u i => hR i u⟩

end
#print axioms CurveSemialgebraic.thin_null
#print axioms curve_linear_of_feasible_interior
end Network
