import Network.CurveComparison
import Network.FormatLawStatistics

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal
noncomputable section

private def rankFlat (d m : ℕ) : (Fin d → Block (m+1)) ≃ Block (d*(m+1)) where
  toFun x j := x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  invFun x i j := x (finProdFinEquiv (i,j))
  left_inv x := by funext i j; simp
  right_inv x := by
    funext j
    exact congrArg x (finProdFinEquiv.apply_symm_apply j)

private theorem rankFlat_measurable (d m : ℕ) : Measurable (rankFlat d m) :=
  Measurable.of_eval fun j => (measurable_pi_apply (finProdFinEquiv.symm j).2).comp
    (measurable_pi_apply (finProdFinEquiv.symm j).1)

private theorem rankUnflat_measurable (d m : ℕ) : Measurable (rankFlat d m).symm :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (finProdFinEquiv (i,j))

private theorem rankFlat_def (D : FormatDefinability) (d m : ℕ) : D.Map (rankFlat d m) := by
  apply D.tuple
  intro j
  let ij : Fin d × Fin (m+1) := finProdFinEquiv.symm j
  change D.Map (fun x : Fin d → Block (m+1) => x ij.1 ij.2)
  have h₁ : D.Map (fun x : Fin d → Block (m+1) => x ij.1) := D.eval ij.1
  have h₂ : D.Map (fun x : Block (m+1) => x ij.2) := D.eval ij.2
  exact D.comp h₁ h₂

private theorem rankUnflat_def (D : FormatDefinability) (d m : ℕ) : D.Map (rankFlat d m).symm :=
  D.tuple fun i => D.tuple fun j => D.eval (finProdFinEquiv (i,j))

private theorem rankPiece_comp (L : CurveOminimal) {X Y W Z : Type} {p : X → Y} {f : Y → W}
    {q : W → Z} (hp : L.code.Map p) (hf : FormatPiecewise L.code f) (hq : L.code.Map q) :
    FormatPiecewise L.code (fun x => q (f (p x))) := by
  obtain ⟨I,hI,U,g,cover,good⟩ := hf
  exact ⟨I,hI,fun j => p ⁻¹' U j,fun j x => q (g j (p x)),fun x => cover (p x),
    fun j => ⟨L.preimage hp (good j).1,L.code.comp (L.code.comp hp (good j).2.1) hq,
      fun x hx => congrArg q ((good j).2.2 hx)⟩⟩

variable {m s d b : ℕ} {S : SideInfo s}

private def rankFlatten (L : CurveOminimal) (f : IndexCode S d b (Block (m+1)) ℝ)
    (hm : Measurable f.send) (hf : FormatLawCode L.code f) : CurveCode L S m d b where
  f := ⟨fun x => f.send (fun i => (rankFlat d m).symm (x i)),
    fun i z => rankFlat d m (f.decode i (z.1,fun j => (rankFlat d m).symm (z.2 j)))⟩
  borel := hm.comp (Measurable.of_eval fun i =>
    (rankUnflat_measurable d m).comp (measurable_pi_apply i))
  pieces i := rankPiece_comp L (L.code.pair L.code.fst (L.code.tuple fun j : S i =>
    L.code.comp (L.code.comp L.code.snd (L.code.eval j)) (rankUnflat_def L.code d m)))
    (hf i) (rankFlat_def L.code d m)

private def rankUnflatten {L : CurveOminimal} (f : CurveCode L S m d b) :
    IndexCode S d b (Block (m+1)) ℝ :=
  ⟨fun x => f.f.send (fun i => rankFlat d m (x i)),
    fun i z => (rankFlat d m).symm (f.f.decode i (z.1,fun j => rankFlat d m (z.2 j)))⟩

private theorem rankUnflatten_borel {L : CurveOminimal} (f : CurveCode L S m d b) :
    Measurable (rankUnflatten f).send :=
  f.borel.comp (Measurable.of_eval fun i => (rankFlat_measurable d m).comp (measurable_pi_apply i))

private theorem rankUnflatten_pieces {L : CurveOminimal} (f : CurveCode L S m d b) :
    FormatLawCode L.code (rankUnflatten f) := fun i =>
  rankPiece_comp L (L.code.pair L.code.fst (L.code.tuple fun j : S i =>
    L.code.comp (L.code.comp L.code.snd (L.code.eval j)) (rankFlat_def L.code d m)))
    (f.pieces i) (rankUnflat_def L.code d m)

private theorem rankLaw_map (a : Fin m → ℝ) (s d : ℕ) :
    (formatLawBlock s d (curveLaw a)).map (fun x i => rankFlat d m (x i)) = curveJoint a s d := by
  have h (i : Fin s) : (Measure.pi (fun _ : Fin d => curveLaw a)).map (rankFlat d m) =
      curveRawLaw a d := by
    have hm : Measurable (fun (x : Block d) (j : Fin d) => formatCurve a (x j)) :=
      Measurable.of_eval fun j => (curve_continuous a).measurable.comp (measurable_pi_apply j)
    unfold curveLaw curveRawLaw
    rw [← Measure.pi_map_pi (fun _ : Fin d => (curve_continuous a).measurable.aemeasurable),
      Measure.map_map (rankFlat_measurable d m) hm]
    rfl
  change (Measure.pi _).map _ = _
  have (i : Fin s) : SigmaFinite ((Measure.pi (fun _ : Fin d => curveLaw a)).map (rankFlat d m)) := by
    rw [h i]
    infer_instance
  rw [Measure.pi_map_pi (fun _ : Fin s => (rankFlat_measurable d m).aemeasurable)]
  exact congrArg Measure.pi (funext h)

private theorem rankWin_pre {L : CurveOminimal} (f : CurveCode L S m d b) :
    (fun x i => rankFlat d m (x i)) ⁻¹' curveWin f.f = formatLawWin (rankUnflatten f) := by
  ext x
  change (∀ i, f.f.decode i (f.f.send (fun j => rankFlat d m (x j)),
    fun j => rankFlat d m (x j)) = rankFlat d m (x i)) ↔ _
  unfold formatLawWin rankUnflatten
  simp only [mem_ofPred_eq, Equiv.symm_apply_eq]

private theorem rankFlatten_inverse (L : CurveOminimal) (f : IndexCode S d b (Block (m+1)) ℝ)
    (hm : Measurable f.send) (hf : FormatLawCode L.code f) :
    rankUnflatten (rankFlatten L f hm hf) = f := by
  cases f
  simp [rankUnflatten,rankFlatten]

private theorem rankLaw_failure {L : CurveOminimal} (a : Fin m → ℝ) (f : CurveCode L S m d b) :
    curveJoint a s d (curveWin f.f)ᶜ = formatLawBlock s d (curveLaw a) (formatLawWin (rankUnflatten f))ᶜ := by
  have hm : Measurable (fun (x : Fin s → Fin d → Block (m+1)) i => rankFlat d m (x i)) :=
    Measurable.of_eval fun i => (rankFlat_measurable d m).comp (measurable_pi_apply i)
  rw [← rankLaw_map a s d, Measure.map_apply hm (curveWin_measurable f).compl, preimage_compl, rankWin_pre]

/-- The operational curve region is the maximal-layer coding region on the same
law. The correspondence reshapes symbols and preserves widths and success. -/
theorem curve_rank_region_eq (S : SideInfo s) (L : CurveOminimal) (a : Fin m → ℝ)
    (mode : CurveCriterion) :
    CurveRateRegion S mode a L =
      FormatLawClosedRates L.code S (curveLaw a) (match mode with | .blockSuccess => false | .aeExact => true) := by
  apply congrArg closure
  apply le_antisymm
  · rintro q ⟨D,B,f,w,_,hD,hW,hw,hs⟩
    refine ⟨w,⟨D,B,fun j => rankUnflatten (f j),hD,fun j => rankUnflatten_borel (f j),
      fun j => rankUnflatten_pieces (f j),?_,hW⟩,hw⟩
    cases mode with
    | aeExact =>
      intro j
      exact mem_ae_iff.mpr ((rankLaw_failure a (f j)).symm ▸ mem_ae_iff.mp (hs j))
    | blockSuccess =>
      simpa [CurveMeets, measureReal_def, rankLaw_failure] using hs
  · rintro q ⟨w,⟨D,B,f,hD,hm,hf,hs,hW⟩,hw⟩
    obtain ⟨j,hj⟩ := eventually_atTop.mp ((tendsto_atTop.mp hD) 1)
    let D' (n : ℕ) := D (n+j)
    let B' (n : ℕ) := B (n+j)
    let g (n : ℕ) := rankFlatten L (f (n+j)) (hm (n+j)) (hf (n+j))
    refine ⟨D',B',g,w,fun n => hj (n+j) (Nat.le_add_left _ _),
      hD.comp (tendsto_add_atTop_nat j),hW.comp (tendsto_add_atTop_nat j),hw,?_⟩
    have hall (n : ℕ) : curveJoint a s (D' n) (curveWin (g n).f)ᶜ =
        formatLawBlock s (D' n) (curveLaw a) (formatLawWin (f (n+j)))ᶜ := by
      rw [rankLaw_failure]
      dsimp only [g]
      rw [rankFlatten_inverse]
    cases mode with
    | aeExact =>
      intro n
      apply mem_ae_iff.mpr
      change curveJoint a s (D' n) (curveWin (g n).f)ᶜ = 0
      rw [hall]
      exact mem_ae_iff.mp (hs (n+j))
    | blockSuccess =>
      simp only [CurveMeets, measureReal_def, hall]
      exact hs.comp (tendsto_add_atTop_nat j)

theorem curve_rank_linearRate_eq (S : SideInfo s) : formatLinearRate S = curveLinearInf S := by
  unfold formatLinearRate curveLinearInf
  congr 1
  ext r
  unfold formatLinearRates curveLinearRates
  constructor
  · rintro ⟨d,b,hd,⟨g,hg⟩,hr⟩
    exact ⟨d,b,hd,g,hg,hr⟩
  · rintro ⟨d,b,hd,g,hg,hr⟩
    exact ⟨d,b,hd,⟨g,hg⟩,hr⟩

end
#print axioms curve_rank_region_eq
end Network
