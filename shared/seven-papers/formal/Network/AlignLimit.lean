import Network.AlignEstimate
noncomputable section
namespace Network.Align
open Filter
open scoped _root_.Topology

private lemma take_pos {f : ℝ → ℝ} {δ : ℝ} (h : Continuous f) (hd : f 0 < δ) :
    ∃ x, 0 < x ∧ f x < δ := by
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < δ :=
    ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hd)
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and he).exists

/-- Order of choices: geometric prior, compact quantile interval,
    broadcast quantizer, singular threshold, finally block length. -/
theorem vanishing (G : Chaos) (W K : ℝ) {δ : ℝ} (hd : 0 < δ)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) :
    ∃ a A L η τ : ℝ, 0 < a ∧ 0 < η ∧ 0 < τ ∧ (∃ f, Inverse A L f) ∧
      ∀ᶠ n in atTop, loss W K a A L η τ (ε n) < δ := by
  have h1 : ∀ᶠ a : ℝ in atTop, 2*W*toll a < δ := by
    have h := toll_zero.const_mul (2*W)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hd)
  obtain ⟨a,ha,hb⟩ := ((eventually_gt_atTop 0).and h1).exists
  have h2 : ∀ᶠ A : ℝ in atTop, 2*W*toll a + 4/A^2*(4*W) < δ := by
    have hh := ((tendsto_const_nhds (x := (4:ℝ))).div_atTop
      (tendsto_pow_atTop (by decide : 2 ≠ 0))).mul_const (4*W)
    have ht := (tendsto_const_nhds (x := 2*W*toll a)).add hh
    rw [zero_mul,add_zero] at ht
    exact ht.eventually (gt_mem_nhds hb)
  obtain ⟨A,hA,hb'⟩ := ((eventually_gt_atTop 0).and h2).exists
  obtain ⟨L,hL,f,hf,hl,hc⟩ := G.quantile A hA
  obtain ⟨η,hη,hη'⟩ := take_pos
    (f := fun η => W*(4*L^2*(K*η)^2)+2*W*toll a+4/A^2*(4*W)) (δ := δ)
    (by fun_prop) (by simpa using hb')
  obtain ⟨τ,hτ,hτ'⟩ := take_pos (f := fun τ => loss W K a A L η τ 0) (δ := δ)
    (by unfold loss; fun_prop) (by simpa [loss] using hη')
  have hc' : Continuous (loss W K a A L η τ) := by unfold loss; fun_prop
  exact ⟨a,A,L,η,τ,ha,hη,hτ,⟨f,hA,hL,hf,hl,hc⟩,
    ((hc'.tendsto 0).comp he).eventually (gt_mem_nhds hτ')⟩

#print axioms vanishing
end Network.Align