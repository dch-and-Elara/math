import Article.Poly

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

def pad (s : Finset E) : (s → ℝ) →ₗ[ℝ] (E→ℝ) where
  toFun x e := if h : e∈s then x ⟨e,h⟩ else 0
  map_add' x y := by ext e;simp;split <;> simp
  map_smul' a x := by ext e;simp

theorem pad_inj (s : Finset E) : Function.Injective (pad s) := by
  intro x y e
  ext i
  simpa [pad,i.property] using congrFun e i.val

theorem pad_local {s : Finset E} (p : s→ℝ) {e} (h : e∉s) : pad s p e=0 := by simp [pad,h]

theorem pad_image {s : Finset E} {x : E→ℝ} (h : ∀ e,e∉s → x e=0) :
    pad s (fun i => x i.val) = x := by
  ext i
  by_cases a : i∈s
  · simp [pad,a]
  rw [pad_local _ a,h i a]

namespace Net
variable (G : Net V E)

def nodes (s : Finset E) := G.verts.filter fun v => (s ∩ G.star v).Nonempty

def incidence (s : Finset E) : (s→ℝ) →ₗ[ℝ] (G.nodes s → ℝ) :=
  LinearMap.pi fun v => ∑ e∈G.star v.val, (LinearMap.proj e).comp (pad s)

theorem inc (s : Finset E) (p : s→ℝ) (v : G.nodes s) :
    G.incidence s p v = ∑ e∈G.star v.val,pad s p e := by
  simp [incidence,LinearMap.sum_apply]

theorem localize {y : E→ℝ} {s : Finset E} (k : ∀ e,e∉s → y e=0) (v) :
    ∑ e∈G.star v,y e = ∑ e∈s ∩ G.star v,y e := by
  exact (sum_subset inter_subset_right (fun e he g =>
    k e (fun b => g (mem_inter.mpr ⟨b,he⟩)))).symm

theorem balanced {s : Finset E} {p : (↥s) → ℝ} (h : p∈LinearMap.ker (G.incidence s))
    {v} (hv : v∈G.verts) : ∑ e∈G.star v,pad s p e =0 := by
  by_cases a : (s ∩ G.star v).Nonempty
  · let t : G.nodes s := ⟨v,mem_filter.mpr ⟨hv,a⟩⟩
    exact (G.inc _ p t).symm.trans (congrFun (LinearMap.mem_ker.mp h) t)
  rw [G.localize (fun _ c => pad_local p c),not_nonempty_iff_eq_empty.mp a,sum_empty]

theorem rank (s : Finset E) :
    s.card ≤ (G.nodes s).card + Module.finrank ℝ (LinearMap.ker (G.incidence s)) := by
  have k := (G.incidence s).finrank_range_add_finrank_ker
  have a := (LinearMap.range (G.incidence s)).finrank_le
  simp only [Module.finrank_pi,Fintype.card_coe] at *
  omega

theorem count_nodes {s} (b : s⊆G.live) :
    ∑ v∈G.nodes s,(s ∩ G.star v).card = 2*s.card := by
  rw [sum_subset (show G.nodes s⊆G.verts from filter_subset _ _) (by
    intro v hv a
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
      fun k => a (mem_filter.mpr ⟨hv,k⟩))),star_card]
  rw [sum_congr rfl (g:=fun _ => 2) (fun e he => by rw [G.active,ite_eq_left (b he)])]
  simp [mul_comm]

theorem degree_sum {s} (b : s⊆G.live) : ∑ v∈G.verts,(s ∩ G.star v).card = 2*s.card := by
  rw [star_card,sum_congr rfl (g:=fun _ => 2) (fun e he => by rw [G.active,ite_eq_left (b he)])]
  simp [mul_comm]
end Net

end
end MatchingEntropy
