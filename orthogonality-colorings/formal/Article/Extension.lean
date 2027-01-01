import Article.Main
import Article.Levels

namespace OrthoColor
open Finset
open scoped symmDiff Matrix
noncomputable section
set_option maxHeartbeats 740000
variable {n d : ℕ}

theorem Solution.pairs (S : Solution n d) (x : Vertex n) :
    series S.A x = 1 + ∑ s ∈ powersetCard 2 (univ:Vertex n), χ s x • S.A s := by
  unfold series
  rw [←add_sum_erase _ _ (mem_univ (∅:Vertex n)),χ_empty,S.q.at_zero,one_smul]
  congr 1
  symm
  apply sum_subset
  · intro s h
    have e := (mem_powersetCard.mp h).2
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
  intro s hs he
  have ne := (mem_erase.mp hs).1
  have h2 : s.card ≠ 2 := fun e => he (mem_powersetCard.mpr ⟨subset_univ _,e⟩)
  rw [S.q.sparse s ne h2,smul_zero]

namespace Coloring
variable (C : Coloring n d n) (a : Fin n) (dn : 4 ∣ n) (hn : 12 ≤ n)
include dn hn

theorem full_projection (x : Vertex n) :
    let A := (C.solution dn hn a).A
    series A x * series A x = (n:ℝ) • series A x := by
  intro A
  let g := fun y => edgePoly A ∅ y + (-(n:ℝ)) • series A y
  have vanish (y : Vertex n) (hy : χ univ y = 1) : g y = 0 := by
    have e : series A y = (n:ℝ) • C.P a y := C.expansion a dn hn y hy
    unfold g edgePoly
    rw [diff_empty,e,smul_mul_assoc,mul_smul_comm,C.idem,neg_smul,add_neg_cancel]
  have big (s : Vertex n) (hs : 4 < s.card) : cf g s = 0 := by
    unfold g
    rw [cf_add,cf_smul,cf_series,edge_coeff]
    have e : A s = 0 := (C.solution dn hn a).vanish s (by omega)
    rw [e,smul_zero,add_zero]
    apply sum_eq_zero
    intro t _
    have h : coeff A s t = 0 := (C.solution dn hn a).q.high _ hs t
    rw [h,smul_zero]
  have e : g x = 0 := by
    rw [←inversion g x]
    exact sum_eq_zero fun s _ => by rw [small_ext (by omega) vanish big s,smul_zero]
  unfold g edgePoly at e
  rwa [diff_empty,neg_smul,←sub_eq_add_neg,sub_eq_zero] at e

theorem formula (x : Vertex n) (hx : χ univ x = 1) :
    (n:ℝ) • C.P a x = 1 + ∑ s ∈ powersetCard 2 (univ:Vertex n),
      χ s x • (C.solution dn hn a).A s :=
  (C.expansion a dn hn x hx).symm.trans ((C.solution dn hn a).pairs x)

end Coloring
end
end OrthoColor
