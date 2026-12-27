import Network.FormatApprox
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

namespace Network

open Set Filter Asymptotics
open scoped _root_.Topology NNReal

variable {s d b : ℕ} {S : SideInfo s}

private abbrev RawIndexBlock (s d : ℕ) := Source (fun _ : Fin s => d)

theorem format_send_derivative_secants (f : IndexCode S d b ℝ ℝ)
    {K : Set (RawIndexBlock s d)} {x : RawIndexBlock s d}
    {J : RawIndexBlock s d →L[ℝ] Block b}
    (hJ : HasFDerivWithinAt f.send J K x)
    (hex : ∀ y ∈ K, ∀ i, f.decode i (f.send y, fun j => y j) = y i)
    (hdir : ∀ v : RawIndexBlock s d, ∃ (w : ℕ → RawIndexBlock s d) (a : ℕ → ℝ),
      (∀ n, w n ∈ K) ∧ Tendsto w atTop (𝓝[K] x) ∧
      Tendsto (fun n => a n • (w n - x)) atTop (𝓝 v)) : FormatExactSecants f x J := by
  intro v
  obtain ⟨w,a,hw,hlim,hscaled⟩ := hdir v
  refine ⟨w,a,fun k => hex _ (hw k),hscaled,?_⟩
  have hr := (hasFDerivWithinAt_iff_isLittleO.mp hJ).comp_tendsto hlim
  have hr' := (isBigO_refl a atTop).smul_isLittleO hr
  have h0 := (isLittleO_one_iff ℝ).mp (hr'.trans_isBigO (hscaled.isBigO_one ℝ))
  have hJlim := (J.continuous.tendsto v).comp hscaled
  have ht := h0.add hJlim
  rw [zero_add] at ht
  apply ht.congr
  intro n
  simp only [Function.comp_apply, map_smul]
  rw [← smul_add, sub_add_cancel]

/-- An invertible derivative of the reached inverse gives the sender's
    derivative within the exactness set by the local inverse calculus.
    Only the raw directional approach is taken from the density argument. -/
theorem format_saturation_inverse_point {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : IndexCode S d b ℝ ℝ) {K : Set (RawIndexBlock s d)} {x : RawIndexBlock s d}
    (aux : RawIndexBlock s d → Z) (H : Block b × Z → RawIndexBlock s d)
    (hcont : ContinuousWithinAt (fun y => (f.send y,aux y)) K x)
    (hx : x ∈ K) (hinv : ∀ y ∈ K, H (f.send y,aux y) = y)
    {D : (Block b × Z) ≃L[ℝ] RawIndexBlock s d}
    (hD : HasFDerivAt H (D : (Block b × Z) →L[ℝ] RawIndexBlock s d) (f.send x,aux x))
    (hex : ∀ y ∈ K, ∀ i, f.decode i (f.send y, fun j => y j) = y i)
    (hdir : ∀ v : RawIndexBlock s d, ∃ (w : ℕ → RawIndexBlock s d) (a : ℕ → ℝ),
      (∀ n, w n ∈ K) ∧ Tendsto w atTop (𝓝[K] x) ∧
      Tendsto (fun n => a n • (w n - x)) atTop (𝓝 v))
    {L : NNReal} (hL : DecoderGains f L) :
    ∃ g : GraphLinearIndexCode S d b, GraphLinearExact g := by
  let F (y : RawIndexBlock s d) := (f.send y,aux y)
  have hF : HasFDerivWithinAt F (D.symm : RawIndexBlock s d →L[ℝ] (Block b × Z)) K x := by
    have hh : Tendsto F (𝓝[K] x) (𝓝[univ] (F x)) := by
      simpa only [nhdsWithin_univ, F] using hcont.tendsto
    exact HasFDerivWithinAt.of_local_left_inverse hh hD.hasFDerivWithinAt hx
      (eventually_mem_nhdsWithin.mono fun y hy => hinv y hy)
  let J := (ContinuousLinearMap.fst ℝ (Block b) Z).comp
    (D.symm : RawIndexBlock s d →L[ℝ] (Block b × Z))
  have hJ : HasFDerivWithinAt f.send J K x :=
    (ContinuousLinearMap.fst ℝ (Block b) Z).hasFDerivAt.comp_hasFDerivWithinAt x hF
  exact format_saturation_secants f x J (hex x hx) (format_send_derivative_secants f hJ hex hdir) hL

#print axioms Network.format_saturation_inverse_point

end Network
