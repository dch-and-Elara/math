import Article.Edmonds
import Article.Chart

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

open Filter

abbrev kernel (G : Net V E) (x : E→ℝ) := LinearMap.ker (G.incidence (supp x))
abbrev Dir (G : Net V E) (x : E→ℝ) := EuclideanSpace ℝ (Fin (Module.finrank ℝ (G.kernel x)))
def face (G : Net V E) (x : E→ℝ) := restrict G.states (supp x)

theorem dir_dim (G : Net V E) (x : E→ℝ) :
    Module.finrank ℝ (G.Dir x) = Module.finrank ℝ (G.kernel x) := by simp [Dir]

theorem directions (a : G.Poly x) (k : G.Slack x) :
    ∃ T : Chart (G.Dir x) (G.face x) x,
      (∀ y,∀ e,e∉supp x → T.lift y e=0) ∧
      (∀ᶠ y in 𝓝 0,T.lift y∈hull (G.face x)) := by
  let L := G.kernel x
  obtain ⟨f⟩ : Nonempty (G.Dir x ≃ₗ[ℝ] L) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (G.dir_dim x)
  let P := (pad (supp x)).comp (L.subtype.comp f.toLinearMap)
  have i : Function.Injective P :=
    (pad_inj _).comp (Subtype.val_injective.comp f.injective)
  have z (e) (he : e∉supp x) : x e=0 := by
    simp at he;exact le_antisymm he (a.nn _)
  have b (j : G.face x) : ∃ y,P y=coord j.val-x := by
    have h := mem_filter.mp j.property
    let d := coord j.val-x
    let r : supp x→ℝ := fun e => d e.val
    have eq : pad (supp x) r=d := pad_image (by
      intro e he
      simp [d,z e he,coord,show e∉j.val from fun u => he (h.2 u)])
    have u : r∈L := by
      apply LinearMap.mem_ker.mpr
      ext v
      have m := (mem_filter.mp v.property).1
      rw [G.inc,eq]
      have c := necessary (G.member_iff.mpr (G.state.mp h.1))
      simp only [d,Pi.sub_apply,sum_sub_distrib,c.degree _ m,a.degree _ m,sub_self,Pi.zero_apply]
    refine ⟨f.symm ⟨r,u⟩,?_⟩
    simp [P,eq,d]
  choose y hy using b
  let T : Chart (G.Dir x) (G.face x) x := ⟨P,i,y,hy⟩
  have w (u) (e) (he : e∉supp x) : T.lift u e=0 := by
    change x e+pad (supp x) (f u).val e = _
    rw [z e he,pad_local _ he,zero_add]
  have g : ∀ᶠ u in 𝓝 0,G.Poly (T.lift u) := by
    apply feasible_of_slack a k T.continuous T.zero
    · intro e he u;exact w u e (by simp [he])
    intro u v hv
    change ∑ e∈G.star v,(x e+pad (supp x) (f u).val e) = _
    rw [sum_add_distrib,a.degree _ hv,G.balanced (f u).property hv,add_zero]
  refine ⟨T,w,?_⟩
  filter_upwards [g] with u j
  exact (restricted (edmonds j) (fun e he => Classical.byContradiction fun m =>
    he.ne' (w u e m))).1

theorem forced (a : G.Poly x) (k : G.Slack x) (b : 6≤G.verts.card) (e : E) : x e<1 := by
  apply (a.one e).lt_of_ne
  intro z
  let S := G.ends G.verts e
  have u : S.card=2 := (G.active e).trans
    (ite_eq_left (a.live ((supp_mem _).mpr (by rw [z];norm_num))))
  have g : S⊆G.verts := filter_subset _ _
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(G.verts \ S).card by
    rw [card_sdiff_of_subset g];omega)
  obtain ⟨v,j⟩ := mem_sdiff.mp hw
  have c := insert_subset v g
  have t : (insert w S).card=3 := by rw [card_insert_of_notMem j,u]
  have h := k (insert w S) ⟨c,by rw [t];decide,t.ge,by rw [card_sdiff_of_subset c];omega⟩
  have p : ∑ i∈G.cut (insert w S),x i ≤ ∑ i∈G.star w,x i := by
    refine le_trans (b:=∑ i∈G.cut (insert w S) ∩ G.star w,x i) ?_
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => a.nn _))
    apply le_of_eq; symm
    apply sum_subset inter_subset_left
    intro i hi q
    have f : i∉G.star w := fun m => q (mem_inter.mpr ⟨hi,m⟩)
    have r := (G.crossing _ _).mp hi
    have d : i≠e := by
      rintro rfl
      have m := card_le_card (show S ⊆ G.ends (insert w S) i from
        fun l hl => mem_filter.mpr ⟨mem_insert_of_mem hl,(mem_filter.mp hl).2⟩)
      omega
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (G.ends (insert w S) i).card by omega)
    obtain ⟨m,y⟩ := mem_filter.mp hl
    have il := mem_filter.mp (show l∈S from (mem_insert.mp m).resolve_left
      (by rintro rfl;exact f y))
    have m := sum_le_sum_of_subset_of_nonneg (f:=x)
      (show {i,e} ⊆ G.star l from insert_subset y (singleton_subset_iff.mpr il.2))
      (fun i _ _ => a.nn i)
    rw [sum_insert (by simp [d]),sum_singleton,a.degree _ il.1,z] at m
    linarith [a.nn i]
  rw [a.degree _ v] at p
  exact h.not_ge p

end Net
end
end MatchingEntropy
