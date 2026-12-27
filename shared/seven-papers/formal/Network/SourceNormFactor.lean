import Network.Tangents

namespace Network.Source
open Filter Set
open scoped _root_.Topology

/-- Johnson–Lindenstrauss, *Extensions of Lipschitz mappings into Hilbert space*,
    Proposition 1 and the reflexive-target remark, applied in finite dimension.
    The ambient Lipschitz extension is a required input. -/
def LinearExtension (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∀ (S : Submodule ℝ E) (u : S →L[ℝ] F) (f : E → F) (L : NNReal),
    LipschitzWith L f → (∀ x : S, f x = u x) →
    ∃ g : E →L[ℝ] F, ‖g‖ ≤ (L : ℝ) ∧ ∀ x : S, g x = u x

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem blowup {f : E → F} {A : X → E} {B : X → F} {x : X}
    {J : X →L[ℝ] E} {D : X →L[ℝ] F} {L : NNReal} [ProperSpace F]
    (hL : LipschitzWith L f) (hA : HasFDerivAt A J x) (hB : HasFDerivAt B D x)
    (h : ∀ y, B y = f (A y)) :
    ∃ g : E → F, LipschitzWith L g ∧ ∀ u, g (J u) = D u := by
  let t (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  let g (n : ℕ) (y : E) := (t n)⁻¹ • (f (A x + t n • y) - f (A x))
  have hg (n : ℕ) : LipschitzWith L (g n) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simp only [g,dist_smul₀,Real.norm_eq_abs,abs_inv,abs_of_pos (ht n),dist_sub_right]
    have he := hL.dist_le_mul (A x + t n • y) (A x + t n • z)
    rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos (ht n)] at he
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by
      field_simp [(ht n).ne'])
  let S : Set (E → F) := Set.univ.pi fun y => Metric.closedBall 0 ((L:ℝ)*‖y‖)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem (n : ℕ) : g n ∈ S := by
    intro y _
    have h0 : g n 0 = 0 := by simp [g]
    simpa [h0] using (hg n).dist_le_mul y 0
  have hmap : Filter.map g atTop ≤ 𝓟 S :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hmem))
  obtain ⟨G,_,hG⟩ := hS.exists_mapClusterPt hmap
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hG
  have hp (y : E) := tendsto_pi_nhds.mp hlim y
  refine ⟨G,LipschitzWith.of_dist_le_mul fun y z => le_of_tendsto_of_tendsto'
    ((hp y).dist (hp z)) tendsto_const_nhds (fun n => (hg n).dist_le_mul y z),?_⟩
  intro u
  have hline : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  have hs : Tendsto t (U : Filter ℕ) (𝓝[≠] 0) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU,?_⟩
    exact tendsto_principal.mpr (Eventually.of_forall fun n => (ht n).ne')
  let a (n : ℕ) := (t n)⁻¹ • (A (x+t n • u) - A x)
  let b (n : ℕ) := (t n)⁻¹ • (B (x+t n • u) - B x)
  have ha : Tendsto a (U : Filter ℕ) (𝓝 (J u)) := by
    simpa [a,Function.comp_def,slope] using
      (hA.comp_hasDerivAt_of_eq 0 hline (by simp)).tendsto_slope_zero.comp hs
  have hb : Tendsto b (U : Filter ℕ) (𝓝 (D u)) := by
    simpa [b,Function.comp_def,slope] using
      (hB.comp_hasDerivAt_of_eq 0 hline (by simp)).tendsto_slope_zero.comp hs
  have he (n : ℕ) : g n (a n) = b n := by
    simp [g,a,b,smul_smul,mul_inv_cancel₀ (ht n).ne',h]
  have hd := (hp (J u)).dist hb
  have hbound (n : ℕ) : dist (g n (J u)) (b n) ≤ (L:ℝ)*dist (J u) (a n) := by
    rw [← he]
    exact (hg n).dist_le_mul _ _
  have hz := le_of_tendsto_of_tendsto' hd
    (((tendsto_const_nhds (x := J u)).dist ha).const_mul (L:ℝ)) hbound
  simpa using hz

/-- The gate need only be Lipschitz at ambient ports. Its realized input and
    output maps are differentiated jointly along the source coordinates. -/
theorem norm_derivative_factor (ext : LinearExtension E F) [ProperSpace F]
    {f : E → F} {A : X → E} {B : X → F} {x : X} {J : X →L[ℝ] E}
    {D : X →L[ℝ] F} {L : NNReal} (hL : LipschitzWith L f)
    (hA : HasFDerivAt A J x) (hB : HasFDerivAt B D x) (h : ∀ y, B y = f (A y)) :
    ∃ T : E →L[ℝ] F, ‖T‖ ≤ (L:ℝ) ∧ ∀ u, T (J u) = D u := by
  obtain ⟨g,hg,he⟩ := blowup hL hA hB h
  let S := J.toLinearMap.range
  let j := J.toLinearMap.rangeRestrict
  obtain ⟨lift,hlift⟩ := j.exists_rightInverse_of_surjective J.toLinearMap.range_rangeRestrict
  have hr (z : S) : J (lift z) = z := congrArg Subtype.val (DFunLike.congr_fun hlift z)
  have h0 : g 0 = 0 := by simpa using he 0
  let U : S →L[ℝ] F := (D.toLinearMap.comp lift).mkContinuous L fun z => by
    change ‖D (lift z)‖ ≤ (L:ℝ)*‖z.val‖
    rw [← he,hr]
    simpa [h0] using hg.dist_le_mul z.val 0
  obtain ⟨T,hT,ht⟩ := ext S U g L hg fun z => by
    change g z = D (lift z)
    rw [← he,hr]
  refine ⟨T,hT,fun u => ?_⟩
  change T (j u).val = _
  rw [ht]
  change D (lift (j u)) = D u
  rw [← he,hr]
  exact he u

#print axioms Network.Source.norm_derivative_factor
end Network.Source
