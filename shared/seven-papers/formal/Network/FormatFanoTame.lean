import Network.FormatCentral
import Network.FormatFanoRMS
import Network.FormatSaturationDAG

namespace Network

open Set MeasureTheory
open scoped _root_.Topology

theorem format_unnumber_linear_code {V : Type} {s d b : ℕ} {S : SideGraph V}
    (e : V ≃ Fin s) (g : GraphLinearIndexCode (numberedSide S e) d b) (hg : GraphLinearExact g) :
    ∃ f : GraphLinearIndexCode S d b, GraphLinearExact f := by
  have hside (i : V) (j : numberedSide S e (e i)) : e.symm j ∈ S i := by
    obtain ⟨k,hk,he⟩ := Finset.mem_map.mp j.property
    rw [← he]
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hk
  let R : (V → Block d) →ₗ[ℝ] (Fin s → Block d) :=
    LinearMap.pi fun i => LinearMap.proj (e.symm i)
  let M (i : V) : ((j : S i) → Block d) →ₗ[ℝ] ((j : numberedSide S e (e i)) → Block d) :=
    LinearMap.pi fun j => LinearMap.proj ⟨e.symm j,hside i j⟩
  let f : GraphLinearIndexCode S d b := ⟨g.send.comp R, fun i => (g.receive (e i)).comp
    ((LinearMap.fst ℝ _ _).prod ((M i).comp (LinearMap.snd ℝ _ _)))⟩
  refine ⟨f,fun x i => ?_⟩
  exact (hg (R x) (e i)).trans (congrArg x (e.symm_apply_apply i))

/-- The central geometry applies on the same uniform source used for
    RMS. The positive-exact execution pays the real-linear Fano width. -/
theorem format_fano_uniform_tame_width (q d b : ℕ)
    (D : FormatCentralDecoder (fanoIndex q) (fun _ => d) b)
    (send : Source (fun _ : Fin (7^q) => d) → Block b)
    (hpos : (iidSource formatUnitUniform (fun _ : Fin (7^q) => d))
      {x | (x,send x) ∈ FormatCentralFeasible D} ≠ 0)
    (T : FormatFiberTheory (fun _ : Fin (7^q) => Block d))
    (hnull : ∀ i A, T.localDef i A → T.localDim i A < d →
      Measure.pi (fun _ : Fin d => formatUnitUniform) A = 0)
    (hproj : T.productDef id (Prod.fst '' FormatCentralFeasible D))
    (hthin : interior (Prod.fst '' FormatCentralFeasible D) = ∅ →
      T.productDim id (Prod.fst '' FormatCentralFeasible D) < ∑ _ : Fin (7^q), (d:ℤ))
    (hchoice : (interior (Prod.fst '' FormatCentralFeasible D)).Nonempty →
      ∃ F : Source (fun _ : Fin (7^q) => d) → Block b,
        (∀ x ∈ interior (Prod.fst '' FormatCentralFeasible D), (x,F x) ∈ FormatCentralFeasible D) ∧
        ∀ V : Set (Source (fun _ : Fin (7^q) => d)), IsOpen V → V.Nonempty →
          ∃ z ∈ V, FormatRegularPoint (formatIndexTopology (fanoIndex q)) (formatCentralMap D F) z) :
    ((58:ℝ)/19)^q*d ≤ b := by
  let μ := iidSource formatUnitUniform (fun _ : Fin (7^q) => d)
  have hthin' (h : interior (Prod.fst '' FormatCentralFeasible D) = ∅) :
      μ (Prod.fst '' FormatCentralFeasible D) = 0 := by
    have hsmall := format_small_of_dimension T (fun _ => univ) (fun _ => d) id hproj
      (fun _ _ _ _ => mem_univ _) (hthin h)
    exact format_small_null (fun _ => Measure.pi (fun _ : Fin d => formatUnitUniform)) _
      (fun i A hs => hnull i A hs.2.1 hs.2.2) hsmall
  obtain ⟨g,hg⟩ := format_central_sections D μ send hpos hthin' hchoice
  obtain ⟨lin,hlin⟩ := format_linear_restrict_equal (a := d) (fun _ => le_rfl) g hg
  obtain ⟨f,hf⟩ := format_unnumber_linear_code (fanoNumbering q) lin hlin
  exact fanoPower_linear_width_lower q f hf

#print axioms Network.format_fano_uniform_tame_width

noncomputable def formatFanoAcyclic (q : ℕ) : Finset (Fin (7^q)) :=
  (fanoPowerAcyclic q).selected.map (fanoNumbering q).toEmbedding

/-- On the same actual uniform law the acyclic width cannot be attained
    by a positively successful exact code with ambient Lipschitz decoders. -/
theorem format_fano_uniform_exact_strict (q d b : ℕ) (hq : 0 < q) (hd : 0 < d)
    (f : IndexCode (fanoIndex q) d b ℝ ℝ) (hms : Measurable f.send)
    {L : NNReal} (hL : DecoderGains f L) (G : FormatSaturationMeasure (formatFanoAcyclic q) d b)
    (hwin : (iidSource formatUnitUniform (fun _ : Fin (7^q) => d))
      {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i} ≠ 0) : 3^q*d < b := by
  let e := fanoNumbering q
  let T := fanoPowerAcyclic q
  let A := formatFanoAcyclic q
  have hcard : A.card = 3^q := by simp [A, formatFanoAcyclic, fanoPowerAcyclic_card]
  let rank (i : Fin (7^q)) := T.rank (e.symm i)
  have hmem {i : Fin (7^q)} (hi : i ∈ A) : e.symm i ∈ T.selected := by
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
    rw [← he, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact hj
  have hrank : ∀ i ∈ A, ∀ j : fanoIndex q i, j.val ∈ A → rank j < rank i := by
    intro i hi j hj
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp j.property
    exact T.side_earlier (e.symm i) (hmem hi) (e.symm j) (hmem hj)
      (by rw [← he, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]; exact ha)
  let E : Set (Fin (7^q) → Block d) := {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i}
  have hE : MeasurableSet E := by
    have hEq : E = ⋂ i, {x | f.decode i (f.send x,fun j => x j) = x i} := by ext x; simp [E]
    rw [hEq]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((hL i).continuous.measurable.comp (hms.prodMk (Measurable.of_eval fun _ => measurable_pi_apply _)))
      (measurable_pi_apply _)
  have hμ : iidSource formatUnitUniform (fun _ : Fin (7^q) => d) ≤ volume := by
    unfold iidSource formatUnitUniform
    simp_rw [← Measure.restrict_pi_pi, ← volume_pi]
    exact Measure.restrict_le_self
  have hvol : volume E ≠ 0 := fun hz => hwin (le_antisymm ((hμ E).trans_eq hz) zero_le)
  obtain ⟨hw,hlin⟩ := format_acyclic_saturation_measure f A rank hrank hL hms G E hE hvol fun _ hx => hx
  rw [hcard] at hw hlin
  by_contra! hn
  have hb : b = 3^q*d := le_antisymm hn hw
  obtain ⟨g,hg⟩ := hlin hb
  obtain ⟨F,hF⟩ := format_unnumber_linear_code e g hg
  have hl := fanoPower_linear_width_lower q F hF
  have hp : (3:ℝ)^q < ((58:ℝ)/19)^q := pow_lt_pow_left₀ (by norm_num) (by norm_num) hq.ne'
  have hb' : (b:ℝ) = (3:ℝ)^q*d := by exact_mod_cast hb
  rw [hb'] at hl
  exact (not_lt_of_ge hl) (mul_lt_mul_of_pos_right hp (by exact_mod_cast hd))

#print axioms Network.format_fano_uniform_exact_strict

end Network
