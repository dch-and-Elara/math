import Network.CurveLanguages

namespace Network
open Set MeasureTheory Filter
open scoped _root_.Topology
noncomputable section
set_option maxHeartbeats 850000

abbrev curveJoint {m : ℕ} (a : Fin m → ℝ) (s d : ℕ) :=
  Measure.pi (fun _ : Fin s => curveRawLaw a d)

theorem curveJoint_map {m : ℕ} (a : Fin m → ℝ) (s d : ℕ) :
    (iidSource formatUnitUniform (fun _ : Fin s => d)).map
      (fun x i => curveBlock a d (x i)) = curveJoint a s d :=
  Measure.pi_map_pi (fun _ => (curveBlock_continuous a d).measurable.aemeasurable)

private theorem parameter_box_ae (s d : ℕ) :
    ∀ᵐ x ∂iidSource formatUnitUniform (fun _ : Fin s => d), ∀ i j, x i j ∈ Icc (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  have hm := (measurePreserving_eval (fun _ : Fin d => formatUnitUniform) j).comp
    (measurePreserving_eval (fun _ : Fin s => Measure.pi (fun _ : Fin d => formatUnitUniform)) i)
  exact hm.quasiMeasurePreserving.ae (ae_iff.mpr formatUnitUniform_supported)

def curveWin {s m d b : ℕ} {S : SideInfo s} (f : IndexCode S (d*(m+1)) b ℝ ℝ) :
    Set (Fin s → Block (d*(m+1))) :=
  {x | ∀ i, f.decode i (f.send x, fun j => x j) = x i}

structure CurveCode (L : CurveOminimal) {s : ℕ} (S : SideInfo s) (m d b : ℕ) where
  f : IndexCode S (d*(m+1)) b ℝ ℝ
  borel : Measurable f.send
  pieces : ∀ i, FormatPiecewise L.code (f.decode i)

private theorem one_piece (L : CurveOminimal) {X Y : Type} {f : X → Y} (h : L.code.Map f) :
    FormatPiecewise L.code f :=
  ⟨Unit, inferInstance, fun _ => univ, fun _ => f, fun _ => ⟨(),mem_univ _⟩,
    fun _ => ⟨L.code.univ,h,fun _ _ => rfl⟩⟩

private theorem piecewise_measurable (L : CurveOminimal) {X Y : Type}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ X] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (h : FormatPiecewise L.code f) : Measurable f := by
  obtain ⟨I,hI,U,g,hcover,hpiece⟩ := h
  let _ := hI
  intro V hV
  have he : f ⁻¹' V = ⋃ i, U i ∩ g i ⁻¹' V := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := hcover x
      refine mem_iUnion.mpr ⟨i,hi,?_⟩
      change g i x ∈ V
      rw [← (hpiece i).2.2 hi]
      exact hx
    · intro hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
      change f x ∈ V
      rw [(hpiece i).2.2 hi]
      exact hx
  rw [he]
  exact .iUnion fun i => (L.borelRel (hpiece i).1).inter ((L.borelMap (hpiece i).2.1) hV)

theorem curveWin_measurable {s m d b : ℕ} {S : SideInfo s} {L : CurveOminimal}
    (f : CurveCode L S m d b) : MeasurableSet (curveWin f.f) := by
  have he : curveWin f.f = ⋂ i, {x | f.f.decode i (f.f.send x,fun j => x j) = x i} := by
    ext x
    simp [curveWin]
  rw [he]
  exact .iInter fun i => measurableSet_eq_fun
    ((piecewise_measurable L (f.pieces i)).comp (f.borel.prodMk
      (Measurable.of_eval fun j => measurable_pi_apply j.val))) (measurable_pi_apply i)

/-- Select one tuple of pieces and use its globally definable extensions.
The original encoder remains unchanged on this positive-probability event. -/
private theorem curve_positive_freeze (L : CurveOminimal) {s d b : ℕ} {S : SideInfo s}
    (f : IndexCode S d b ℝ ℝ) (pieces : ∀ i, FormatPiecewise L.code (f.decode i))
    (μ : Measure (Fin s → Block d)) (pos : μ {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i} ≠ 0) :
    ∃ D : FormatCentralDecoder S (fun _ => d) b, (∀ i, L.code.Map (D.decode i)) ∧
      μ {x | (x,f.send x) ∈ FormatCentralFeasible D} ≠ 0 := by
  classical
  choose I hI U g hcover h using pieces
  let _ (i : Fin s) : Countable (I i) := hI i
  let Win := {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i}
  let W (c : ∀ i, I i) := {x | ∀ i, (f.send x,fun j : S i => x j.val) ∈ U i (c i)}
  have hc : Win ⊆ ⋃ c, Win ∩ W c := by
    intro x hx
    choose c hc using fun i => hcover i (f.send x,fun j => x j)
    exact mem_iUnion.mpr ⟨c,hx,hc⟩
  have hn : ∃ c, μ (Win ∩ W c) ≠ 0 := by
    by_contra! hall
    exact pos (measure_mono_null hc (measure_iUnion_null hall))
  obtain ⟨c,hc⟩ := hn
  refine ⟨⟨fun i => g i (c i)⟩,fun i => (h i (c i)).2.1,?_⟩
  intro hz
  apply hc (measure_mono_null ?_ hz)
  intro x hx i
  exact ((h i (c i)).2.2 (hx.2 i)).symm.trans (hx.1 i)

private theorem curve_linear_of_positive (L : CurveOminimal) {s d b : ℕ} {S : SideInfo s}
    (f : IndexCode S d b ℝ ℝ) (pieces : ∀ i, FormatPiecewise L.code (f.decode i))
    (μ : Measure (Fin s → Block d)) (pos : μ {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i} ≠ 0)
    (thin : ∀ A : Set (Fin s → Block d), L.code.Rel A → interior A = ∅ → μ A = 0) :
    ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g := by
  obtain ⟨D,hD,hpos⟩ := curve_positive_freeze L f pieces μ pos
  apply curve_linear_of_feasible_interior L D hD
  by_contra! he
  apply hpos
  apply measure_mono_null (t := Prod.fst '' FormatCentralFeasible D) _
    (thin _ (curve_feasible_definable L D hD) he)
  exact fun x hx => ⟨(x,f.send x),hx,rfl⟩

theorem curve_semialgebraic_converse (L : CurveSemialgebraic) {s m d b : ℕ} {S : SideInfo s}
    (a : Fin m → ℝ) (ha : LinearIndependent ℚ a) (f : CurveCode L.geom S m d b)
    (pos : curveJoint a s d (curveWin f.f) ≠ 0) :
    ∃ g : GraphLinearIndexCode S (d*(m+1)) b, GraphLinearExact g :=
  curve_linear_of_positive L.geom f.f f.pieces _ pos (fun _ => L.thin_null a ha)

def curveLiftRawCode (L : CurveOminimal) {s m d b : ℕ} {S : SideInfo s}
    (g : GraphLinearIndexCode S (d*(m+1)) b) : CurveCode L S m d b where
  f := ⟨g.send,fun i => g.receive i⟩
  borel := g.send.continuous_of_finiteDimensional.measurable
  pieces i := one_piece L (L.linear (g.receive i))

theorem curveLiftRaw_exact (L : CurveOminimal) {s m d b : ℕ} {S : SideInfo s}
    (a : Fin m → ℝ) (g : GraphLinearIndexCode S (d*(m+1)) b) (hg : GraphLinearExact g) :
    ∀ᵐ x ∂curveJoint a s d, x ∈ curveWin (curveLiftRawCode L g).f :=
  Filter.Eventually.of_forall hg

private def clippedCurve {m : ℕ} (a : Fin m → ℝ) (t : ℝ) : Block (m+1) :=
  Fin.cases t (fun i => curveRestricted (fun x : Block 1 => Real.exp (a i*x 0)) (fun _ => t))

private theorem clippedChart_def (L : CurveRestrictedAnalytic) {m : ℕ} (a : Fin m → ℝ) :
    L.geom.code.Map (clippedCurve a) := by
  apply L.geom.code.tuple
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact L.geom.linear (LinearMap.id (R := ℝ) (M := ℝ))
  · apply (L.scalarGraph _).mpr
    apply L.formulas.mpr
    have han : AnalyticOnNhd ℝ (fun x : Block 1 => Real.exp (a j*x 0))
        (univ.pi fun _ => Icc (-1:ℝ) 1) := by
      intro x _
      have hproj : AnalyticAt ℝ (fun x : Block 1 => x 0) x :=
        (ContinuousLinearMap.proj (0 : Fin 1) : Block 1 →L[ℝ] ℝ).analyticAt x
      exact analyticAt_rexp.comp (analyticAt_const.mul hproj)
    convert CurveAnalyticSet.restricted (fun x : Block 1 => Real.exp (a j*x 0)) han using 1
    ext z
    have he : (fun _ : Fin 1 => z 0) = (fun i : Fin 1 => z i.castSucc) := by
      funext i
      exact congrArg z (by fin_cases i; rfl)
    simp only [clippedCurve,Fin.cases_succ,he,show Fin.last 1 = 1 from rfl,mem_ofPred_eq]

private theorem clippedChart_eq {m : ℕ} (a : Fin m → ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    clippedCurve a t = formatCurve a t := by
  classical
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [clippedCurve,Fin.cases_succ,formatCurve,curveRestricted]
  have hbox : (fun _ : Fin 1 => t) ∈ univ.pi (fun _ => Icc (-1:ℝ) 1) :=
    mem_univ_pi.mpr fun _ => ⟨by linarith [ht.1],ht.2⟩
  rw [ite_eq_left hbox]

private def clippedBlock {m : ℕ} (a : Fin m → ℝ) (d : ℕ) (t : Block d) : Block (d*(m+1)) :=
  fun k => let j := finProdFinEquiv.symm k; clippedCurve a (t j.1) j.2

private theorem clippedBlock_def (L : CurveRestrictedAnalytic) {m : ℕ} (a : Fin m → ℝ) (d : ℕ) :
    L.geom.code.Map (clippedBlock a d) := by
  apply L.geom.code.tuple
  intro k
  let j : Fin d × Fin (m+1) := finProdFinEquiv.symm k
  have hp : L.geom.code.Map (fun x : Block d => x j.1) := L.geom.code.eval j.1
  have hq : L.geom.code.Map (fun x : Block (m+1) => x j.2) := L.geom.code.eval j.2
  exact L.geom.code.comp (L.geom.code.comp hp (clippedChart_def L a)) hq

private theorem clippedBlock_eq {m d : ℕ} (a : Fin m → ℝ) (t : Block d) (ht : ∀ j, t j ∈ Icc (0:ℝ) 1) :
    clippedBlock a d t = curveBlock a d t := by
  funext k
  exact congrFun (clippedChart_eq a (ht (finProdFinEquiv.symm k).1)) _

private theorem parameters_def (L : CurveOminimal) (m d : ℕ) :
    L.code.Map (curveParameters (m := m) d) := L.code.tuple fun j => L.code.eval (finProdFinEquiv (j,0))

def curveLiftAnalyticCode (L : CurveRestrictedAnalytic) {s m d b : ℕ} {S : SideInfo s}
    (a : Fin m → ℝ) (g : GraphLinearIndexCode S d b) : CurveCode L.geom S m d b where
  f := ⟨fun x => g.send (fun i => curveParameters d (x i)),
    fun i z => clippedBlock a d (g.receive i (z.1,fun j => curveParameters d (z.2 j)))⟩
  borel := g.send.continuous_of_finiteDimensional.measurable.comp
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_pi_apply (finProdFinEquiv (j,0))).comp (measurable_pi_apply i))
  pieces i := by
    let X := Block b × ((j : S i) → Block (d*(m+1)))
    let p (z : X) := (z.1,fun j : S i => curveParameters d (z.2 j))
    have hpj (j : S i) : L.geom.code.Map (fun z : X => z.2 j) :=
      L.geom.code.comp L.geom.code.snd (L.geom.code.eval j)
    have hp : L.geom.code.Map p := L.geom.code.pair L.geom.code.fst
      (L.geom.code.tuple fun j => L.geom.code.comp (hpj j) (parameters_def L.geom m d))
    exact one_piece L.geom (L.geom.code.comp (g := clippedBlock a d)
      (L.geom.code.comp hp (L.geom.linear (g.receive i)))
      (clippedBlock_def L a d))

theorem curveLiftAnalytic_exact (L : CurveRestrictedAnalytic) {s m d b : ℕ} {S : SideInfo s}
    (a : Fin m → ℝ) (g : GraphLinearIndexCode S d b) (hg : GraphLinearExact g) :
    ∀ᵐ x ∂curveJoint a s d, x ∈ curveWin (curveLiftAnalyticCode L a g).f := by
  let μ := iidSource formatUnitUniform (fun _ : Fin s => d)
  let F (x : Fin s → Block d) (i : Fin s) := curveBlock a d (x i)
  let K : Set (Block (d*(m+1))) := curveBlock a d '' (univ.pi fun _ => Icc (0:ℝ) 1)
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (curveBlock_continuous a d)
  have hm : Measurable F := Measurable.of_eval fun i =>
    (curveBlock_continuous a d).measurable.comp (measurable_pi_apply i)
  have hfull : ∀ᵐ x ∂curveJoint a s d, x ∈ univ.pi (fun _ => K) := by
    rw [← curveJoint_map a s d]
    change ∀ᵐ x ∂μ.map F, x ∈ univ.pi (fun _ => K)
    apply (ae_map_iff hm.aemeasurable (MeasurableSet.univ_pi fun _ => hK.isClosed.measurableSet)).mpr
    filter_upwards [parameter_box_ae s d] with x hx
    exact mem_univ_pi.mpr fun i => ⟨x i,mem_univ_pi.mpr (hx i),rfl⟩
  filter_upwards [hfull] with x hx
  choose t ht hx using mem_univ_pi.mp hx
  intro i
  have he : (fun j => curveParameters d (x j)) = t := by
    funext j
    rw [← hx j,curveParameters_block]
  change clippedBlock a d (g.receive i (g.send (fun j => curveParameters d (x j)),
    fun j : S i => curveParameters d (x j.val))) = x i
  rw [he,show (fun j : S i => curveParameters d (x j)) = (fun j : S i => t j) from
    congrArg (fun u : Fin s → Block d => fun j : S i => u j) he,hg t i]
  exact (clippedBlock_eq a (t i) (mem_univ_pi.mp (ht i))).trans (hx i)

theorem curve_analytic_converse (L : CurveRestrictedAnalytic) {s m d b : ℕ} {S : SideInfo s}
    (a : Fin m → ℝ) (f : CurveCode L.geom S m d b) (pos : curveJoint a s d (curveWin f.f) ≠ 0) :
    ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g := by
  let μ := iidSource formatUnitUniform (fun _ : Fin s => d)
  let F (x : Fin s → Block d) (i : Fin s) := curveBlock a d (x i)
  let g : IndexCode S d b ℝ ℝ := ⟨f.f.send ∘ F,fun i z =>
    curveParameters d (f.f.decode i (z.1,fun j => clippedBlock a d (z.2 j)))⟩
  have hpieces (i : Fin s) : FormatPiecewise L.geom.code (g.decode i) := by
    let p (z : Block b × ((j : S i) → Block d)) := (z.1,fun j => clippedBlock a d (z.2 j))
    have hp : L.geom.code.Map p := L.geom.code.pair L.geom.code.fst
      (L.geom.code.tuple fun j : S i => L.geom.code.comp (g := clippedBlock a d)
        (L.geom.code.comp L.geom.code.snd (L.geom.code.eval j)) (clippedBlock_def L a d))
    obtain ⟨I,hI,U,h,hU,hh⟩ := f.pieces i
    exact ⟨I,hI,fun j => p ⁻¹' U j,fun j z => curveParameters d (h j (p z)),
      fun z => hU (p z),fun j => ⟨L.geom.preimage hp (hh j).1,
        L.geom.code.comp (L.geom.code.comp hp (hh j).2.1) (parameters_def L.geom m d),
        fun z hz => congrArg (curveParameters d) ((hh j).2.2 hz)⟩⟩
  apply curve_linear_of_positive L.geom g hpieces μ _ (fun _ => L.thin_null)
  intro hz
  apply pos
  have hm : MeasurableSet (curveWin f.f) := curveWin_measurable f
  rw [← curveJoint_map a s d]
  change μ.map F (curveWin f.f) = 0
  have hmF : Measurable F := Measurable.of_eval fun i =>
    (curveBlock_continuous a d).measurable.comp (measurable_pi_apply i)
  rw [Measure.map_apply hmF hm]
  let Box : Set (Fin s → Block d) := univ.pi fun _ => univ.pi fun _ => Icc (0:ℝ) 1
  have hBox : μ Boxᶜ = 0 := by
    apply ae_iff.mp
    change ∀ᵐ x ∂μ, x ∈ Box
    exact (parameter_box_ae s d).mono fun _ hx => mem_univ_pi.mpr fun i => mem_univ_pi.mpr (hx i)
  apply measure_mono_null (t := {x | ∀ i, g.decode i (g.send x,fun j => x j) = x i} ∪ Boxᶜ) _
    (measure_union_null hz hBox)
  intro x hx
  by_cases h : x ∈ Box
  · left
    intro i
    have raw := hx i
    change curveParameters d (f.f.decode i (f.f.send (F x),fun j => clippedBlock a d (x j))) = x i
    rw [show (fun j : S i => clippedBlock a d (x j)) = (fun j : S i => F x j) from
      funext fun j => clippedBlock_eq a (x j) (mem_univ_pi.mp (mem_univ_pi.mp h j)),raw]
    exact curveParameters_block a (x i)
  · exact Or.inr h

end
#print axioms curve_semialgebraic_converse
#print axioms curve_analytic_converse
#print axioms curveLiftAnalytic_exact
end Network
