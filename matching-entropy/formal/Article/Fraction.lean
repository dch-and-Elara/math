import Article.Degrees

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

def frac (x : E→ℝ) := univ.filter fun e => 0 < x e ∧ x e < 1
def supp (x : E→ℝ) := univ.filter fun e => 0 < x e

@[simp] theorem frac_mem (e) : e∈frac x ↔ 0<x e ∧ x e<1 := by simp [frac]
@[simp] theorem supp_mem (e) : e∈supp x ↔ 0<x e := by simp [supp]

theorem Poly.live (a : G.Poly x) : supp x⊆G.live := fun e he =>
  Classical.byContradiction fun b => ((supp_mem e).mp he).ne' (a.dead e b)

theorem Poly.frac_sub (a : G.Poly x) : frac x⊆G.live :=
  fun e he => a.live ((supp_mem e).mpr ((frac_mem e).mp he).1)

theorem Poly.touch (a : G.Poly x) {v} (hv : v∈G.nodes (frac x)) {e}
    (he : e∈G.star v) (p : 0 < x e) : e∈frac x := by
  obtain ⟨b,i,m⟩ := mem_filter.mp hv
  obtain ⟨g,h⟩ := mem_inter.mp m
  obtain ⟨u,y⟩ := (frac_mem i).mp g
  refine (frac_mem e).mpr ⟨p,?_⟩
  by_cases d : i=e
  · exact d ▸ y
  have k := sum_le_sum_of_subset_of_nonneg (f:=x)
    (show {i,e} ⊆ G.star v from insert_subset h (singleton_subset_iff.mpr he))
    (fun i _ _ => a.nn i)
  rw [sum_insert (by simp [d]),sum_singleton,a.degree v b] at k
  linarith

theorem Poly.two (a : G.Poly x) (v) (hv : v∈G.nodes (frac x)) :
    2 ≤ (frac x∩G.star v).card := by
  have g := mem_filter.mp hv
  have k := card_pos.mpr g.2
  by_contra! c
  obtain ⟨i,h⟩ := card_eq_one.mp (show (frac x∩G.star v).card=1 by omega)
  have y : ∑ e∈frac x∩G.star v,x e=1 := by
    rw [sum_subset inter_subset_right _ ,a.degree v g.1]
    intro e he b
    exact (a.nn e).eq_or_lt.resolve_right (fun p => b (mem_inter.mpr ⟨a.touch hv he p,he⟩)) |>.symm
  have z : i∈frac x := (mem_inter.mp (show i∈frac x∩G.star v by simp [h])).1
  rw [h,sum_singleton] at y
  exact ((frac_mem _).mp z).2.ne y

theorem Poly.square (a : G.Poly x) (j : Function.Injective (G.incidence (frac x))) :
    (∀ v∈G.nodes (frac x),(frac x∩G.star v).card = 2) ∧
    Function.Surjective (G.incidence (frac x)) := by
  have b := LinearMap.finrank_le_finrank_of_injective j
  simp only [Module.finrank_pi,Fintype.card_coe] at b
  have m := G.count_nodes a.frac_sub
  have u := sum_le_sum a.two
  rw [sum_const,smul_eq_mul,m] at u
  have d : (G.nodes (frac x)).card=(frac x).card := by omega
  constructor
  · have h := (sum_eq_sum_iff_of_le a.two).mp (by
      rw [sum_const,smul_eq_mul,d,m];ring)
    exact fun v hv => (h v hv).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp only [Module.finrank_pi,Fintype.card_coe,d])).mp j

theorem Poly.spike (a : G.Poly x) (j : Function.Injective (G.incidence (frac x)))
    (v : V) :
    ∃ y : E→ℝ, ∀ w∈G.nodes (frac x), ∃ e f, e≠f ∧ frac x∩G.star w={e,f} ∧
        y e + y f = if w=v then 1 else 0 := by
  obtain ⟨b,u⟩ := a.square j
  obtain ⟨p,h⟩ := u (fun w => if w.val=v then 1 else 0)
  refine ⟨pad _ p,?_⟩
  intro w hw
  obtain ⟨e,f,k,t⟩ := card_eq_two.mp (b w hw)
  refine ⟨e,f,k,t,?_⟩
  have m := congrFun h ⟨w,hw⟩
  rw [G.inc,G.localize (fun _ b => pad_local _ b)] at m
  change (∑ i∈frac x ∩ G.star w,pad _ p i) = _ at m
  rw [t,sum_insert (by simp [k]),sum_singleton] at m
  exact m

end Net
end
end MatchingEntropy
