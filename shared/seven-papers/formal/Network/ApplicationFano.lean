import Network.ApplicationFanoAffine
import Network.ApplicationFanoRMS

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal

/-- Growing-block vanishing RMS in the continuous piecewise-affine class. The
    encoder bound and receiver gains are uniform in the block sequence. -/
def ApplicationFanoAffineRMSLimits (S : SideInfo s) (μ : Measure ℝ) : Set ℝ :=
  {r | ∃ (R : ℝ) (L : NNReal) (d b : ℕ → ℕ) (f : ∀ j, IndexCode S (d j) (b j) ℝ ℝ),
    0 ≤ R ∧ (∀ j, 0 < d j) ∧ Tendsto d atTop atTop ∧
    (∀ j, Measurable (f j).send ∧ EncoderBound (f j) R ∧ DecoderGains (f j) L ∧
      ApplicationFanoAffineCode (f j)) ∧
    Tendsto (fun j => formatIndexMSE S μ (f j)) atTop (𝓝 0) ∧
    Tendsto (fun j => (b j : ℝ)/d j) atTop (𝓝 r)}

theorem application_fano_affine_RMS (q : ℕ) :
    closure (ApplicationFanoAffineRMSLimits (fanoIndex q) formatUnitUniform) = Ici ((3:ℝ)^q) := by
  apply le_antisymm
  · rw [← format_fano_uniform_RMS q]
    apply closure_mono
    rintro r ⟨R,L,d,b,f,hR,hd,hD,hf,he,hr⟩
    exact ⟨R,L,d,b,f,hR,hd,hD,fun j => ⟨(hf j).1,(hf j).2.1,(hf j).2.2.1⟩,he,hr⟩
  · rw [← application_fano_cone_RMS q]
    apply closure_mono
    rintro r ⟨R,L,d,b,f,hR,hd,hD,hf,he,hr⟩
    exact ⟨R,L,d,b,f,hR,hd,hD,fun j => ⟨(hf j).1,(hf j).2.1,(hf j).2.2.1,
      application_fano_cone_is_affine (f j) (hf j).2.2.2⟩,he,hr⟩

/-- The same Fano side graph, independent uniform law and continuous piecewise-affine
    map class have RMS endpoint 3^q and the larger positive-exact
    width bound. The exact assertion applies to each actual block code. -/
theorem application_fano_same_law_affine_separation
    (L : CurveOminimal) (T : ApplicationFanoDimensions L)
    {signature : Language.Signature} (M : Language.Interprets signature L.code) (q : ℕ) :
    closure (ApplicationFanoAffineRMSLimits (fanoIndex q) formatUnitUniform) = Ici ((3:ℝ)^q) ∧
    ∀ {d b : ℕ} (f : IndexCode (fanoIndex q) d b ℝ ℝ), ApplicationFanoAffineCode f →
      (iidSource formatUnitUniform (fun _ : Fin (7^q) => d))
        {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i} ≠ 0 →
      ((58:ℝ)/19)^q*d ≤ b := by
  refine ⟨application_fano_affine_RMS q,?_⟩
  intro d b f hf hwin
  exact application_fano_positive_tame_width L T f (application_fano_affine_decode_map L M f hf) hwin

theorem application_fano_affine_separation_factor {q d b : ℕ} (hd : 0 < d)
    (hwidth : ((58:ℝ)/19)^q*d ≤ b) :
    (1+(1:ℝ)/57)^q ≤ ((b:ℝ)/d)/(3:ℝ)^q := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hthree : (0:ℝ) < (3:ℝ)^q := by positivity
  apply (le_div_iff₀ hthree).mpr
  apply (le_div_iff₀ hd').mpr
  rw [← mul_pow, show (1+(1:ℝ)/57)*3 = (58:ℝ)/19 by norm_num]
  exact hwidth

#print axioms Network.application_fano_same_law_affine_separation
#print axioms Network.application_fano_affine_separation_factor

end Network
