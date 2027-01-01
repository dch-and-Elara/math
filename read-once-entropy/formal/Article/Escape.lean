import Article.Surface

namespace ReadOnce
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 870000

theorem uniform_gap {ε : ℝ} (hp : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {A : Cube} {f : Func A} (i : A.I), Read f → ε ≤ inf f i → ratio f i ≤ cap-δ := by
  let M := max 1 (2/ε)
  let q := fun x => G x - G (x/2)
  have hq : Continuous q := by unfold q;fun_prop
  obtain ⟨z,hz,least⟩ := (isCompact_Icc (a:=1) (b:=M)).exists_isMinOn
    (nonempty_Icc.mpr (le_max_left _ _)) hq.continuousOn
  have pos : 0 < q z := by
    have z1 : 1 ≤ z := hz.1
    exact sub_pos.mpr (increasing (mem_Ici.mpr (by linarith : 0 ≤ z/2))
      (mem_Ici.mpr (by linarith : 0 ≤ z)) (by linarith))
  refine ⟨ε*q z,mul_pos hp pos,?_⟩
  intro A f i h e
  have t := hp.trans_le e
  let x := xcoord f i
  let y := ycoord f i
  obtain ⟨a,b⟩ := domain h t
  change 1 ≤ x at a
  change 1 ≤ y at b
  have mx := le_max_left x y
  have my := le_max_right x y
  have le : max x y ≤ M := by
    have he : x+y = 2/inf f i := by unfold x y xcoord ycoord;ring
    have u : x+y ≤ 2/ε := he.trans_le (div_le_div_of_nonneg_left (by norm_num) hp e)
    exact (show max x y ≤ 2/ε from max_le (by linarith) (by linarith)).trans (le_max_right _ _)
  have zle : q z ≤ q (max x y) := least (show max x y ∈ Icc 1 M from ⟨a.trans mx,le⟩)
  have g : G ((x-y)/2) ≤ G (max x y/2) := by
    rw [← G_abs]
    exact G_mono (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have lt : q z ≤ G (max x y) - G ((x-y)/2) := zle.trans (sub_le_sub_left g _)
  have bound := (mul_le_mul e lt pos.le t.le).trans (quantitative h i t).2
  linarith

theorem vanishing {A : ℕ → Cube} {f : ∀ m, Func (A m)} {i : ∀ m,(A m).I}
    (h : ∀ m,Read (f m)) (lim : Tendsto (fun m => ratio (f m) (i m)) atTop (𝓝 cap)) :
    Tendsto (fun m => inf (f m) (i m)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le (inf_ge _ _)
  intro ε he
  obtain ⟨δ,hd,q⟩ := uniform_gap he
  filter_upwards [lim.eventually (lt_mem_nhds (show cap-δ < cap by linarith))] with m hm
  exact lt_of_not_ge fun e => (q (i m) (h m) e).not_gt hm
end
end ReadOnce
