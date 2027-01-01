import Article.Graph

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

def Poly (G : Net V E) (x : E → ℝ) :=
  (∀ e,0 ≤ x e) ∧ (∀ e,e∉G.live → x e=0) ∧
  (∀ v∈G.verts,∑ e∈G.star v,x e=1) ∧
  (∀ S⊆G.verts,Odd S.card → 1 ≤ ∑ e∈G.cut S,x e)

theorem Poly.nn (h : G.Poly x)  : ∀ e,0≤x e := h.1
theorem Poly.dead (h : G.Poly x)  : ∀ e,e∉G.live → x e=0 := h.2.1
theorem Poly.degree (h : G.Poly x)  : ∀ v∈G.verts,∑ e∈G.star v,x e=1 := h.2.2.1
theorem Poly.odd (h : G.Poly x)  : ∀ S⊆G.verts,Odd S.card → 1 ≤ ∑ e∈G.cut S,x e := h.2.2.2

theorem Poly.one (h : G.Poly x) (e) : x e ≤ 1 := by
  by_cases a : e∈G.live
  · obtain ⟨v,hv,b⟩ := (G.live_iff e).mp a
    exact (single_le_sum (f:=x) (fun _ _ => h.nn _) b).trans_eq (h.degree v hv)
  rw [h.dead e a];norm_num

theorem Poly.total (h : G.Poly x) : 2 * ∑ e,x e = G.verts.card := by
  have k := G.sum_stars G.verts univ x
  simp only [univ_inter] at k
  rw [sum_congr rfl h.degree,sum_const,nsmul_eq_mul,mul_one] at k
  rw [k,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [G.active]
  split
  · norm_num
  next a => simp [h.dead e a]

omit [Fintype E] in
theorem mean_sum (A : Family E) (p : A→ℝ) (s : Finset E) :
    ∑ e∈s, mean A p e = ∑ j : A,p j * (j.val ∩ s).card := by
  simp only [point]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    rw [←mul_sum,inter_comm,←filter_mem_eq_inter]
    simp only [coord,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem necessary (a : x∈hull G.states) : G.Poly x := by
  refine ⟨fun e => (marginals a e).1,?_⟩
  obtain ⟨p,w,rfl⟩ := a
  refine ⟨?_,?_,?_⟩
  · intro e he
    rw [line]
    exact sum_eq_zero fun m hm => (he ((G.valid m).1 (mem_filter.mp hm).2)).elim
  · intro v hv
    rw [mean_sum]
    simp only [fun m => (G.valid m).2 v hv,Nat.cast_one,mul_one,w.total]
  intro T hT o
  rw [mean_sum,←w.total]
  apply sum_le_sum
  intro i _
  exact le_mul_of_one_le_right (w.nonneg i) (by exact_mod_cast G.odd_cut (G.valid i) hT o)

theorem member_iff {A : Finset E} : coord A∈hull G.states ↔ G.Perfect A := by
  constructor
  · intro h
    have k := necessary h
    constructor
    · intro e he
      by_contra a
      have := k.dead e a
      simp [coord,he] at this
    intro v hv
    have b := k.degree v hv
    simp only [coord,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_eq_one] at b
    rw [inter_comm,←filter_mem_eq_inter]
    exact b
  intro h
  rw [hull_eq]
  exact subset_convexHull ℝ _ ⟨⟨A,G.state.mpr h⟩,rfl⟩

def Proper (G : Net V E) (S : Finset V) :=
  S⊆G.verts ∧ Odd S.card ∧ 3≤S.card ∧ 3≤(G.verts \ S).card

def Slack (G : Net V E) (x : E→ℝ) :=
  ∀ S, G.Proper S → 1 < ∑ e∈G.cut S,x e

theorem even_order (h : G.Poly x) : Even G.verts.card := by
  by_contra a
  have k := h.odd _ Subset.rfl (Nat.not_even_iff_odd.mp a)
  have q : G.cut G.verts = ∅ := by
    ext e
    rw [G.crossing,G.active];split <;> simp
  norm_num [q] at k

omit [Fintype E] in
theorem Proper.other {S} (a : G.Proper S) (b : Even G.verts.card) :
    G.Proper (G.verts \ S) := by
  refine ⟨sdiff_subset,?_,a.2.2.2,?_⟩
  · rw [card_sdiff_of_subset a.1]
    have h := card_le_card a.1;have u := Nat.even_iff.mp b;have v := Nat.odd_iff.mp a.2.1;rw [Nat.odd_iff];omega
  rw [_root_.sdiff_sdiff_eq_self a.1]
  exact a.2.2.1

end Net
end
end MatchingEntropy
