import Affine.BandRows
open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def large (k r : ℕ) :=
  let d := 2*k+r
  4*(r*d) + 16*d*d

lemma active (F : Cube κ →ₗ[Bit] Cube ι) {d : ℕ} (h : ∀ a, wt (F a) ≤ d) :
    ∃ A : Finset ι, A.card ≤ Fintype.card κ*d ∧ ∀ a, sites (F a) ⊆ A := by
  let A := univ.biUnion (fun i => sites (F (axis i)))
  refine ⟨A,card_biUnion_le.trans ?_,?_⟩
  · simpa [wt] using sum_le_sum (s:=univ) fun i _ => h (axis i)
  intro a j hj
  by_contra hn
  apply mem_sites.mp hj
  calc
    _ = (∑ i ∈ sites a, F (axis i)) j := by rw [← map_sum,sum_axes]
    _ = 0 := by
      rw [Finset.sum_apply]
      apply sum_eq_zero
      intro i _
      by_contra he
      exact hn (mem_biUnion.mpr ⟨i,mem_univ _,mem_sites.mpr he⟩)

lemma greedy (T : Change ι) (L : Finset ι) (d : ℕ)
    (hsize : Fintype.card ι + 2*(d*(4*d)) < 2*L.card)
    (hrow : ∀ j ∈ L, 2 ≤ (row T j).card ∧ (row T j).card ≤ 4*d)
    (k : ℕ) (hb : ∀ x, wt x ≤ k → wt (T x) ≤ d) :
    ∃ x, wt x ≤ k ∧ 2*k ≤ hits (T x) L := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hh⟩ := ih (fun x h => hb x (Nat.le_succ_of_le h))
    have he : hits (T x) L ≤ d :=
      (card_le_card inter_subset_left).trans (hb x (Nat.le_succ_of_le hx))
    obtain ⟨i,hi⟩ := improve T L d hsize hrow (T x) he
    refine ⟨x+axis i,(wt_add _ _).trans (Nat.add_le_add hx (wt_axis _).le),?_⟩
    rw [map_add]
    omega

lemma heavy_band {p : Cube κ →ₗ[Bit] Cube ι} (hin : Function.Injective p)
    (hall : ∃ a, p a = fun _ => 1) {k : ℕ}
    (hn : large k (Fintype.card κ) < Fintype.card ι) (T : Change ι) :
    ∃ x a, wt x ≤ k ∧ 2*k+Fintype.card κ ≤ wt (T (x+p a)) := by
  let F := T.toLinearMap.comp p
  have hf : Function.Injective F := T.injective.comp hin
  let d := 2*k+Fintype.card κ
  by_cases hk : k = 0
  · obtain ⟨a,h⟩ := heavy_translate F hf 0 univ (fun _ => subset_univ _)
    exact ⟨0,a,by simp,by simpa [F,hk,wt] using h⟩
  by_contra! h
  have hb (x : Cube ι) (hx : wt x ≤ k) : wt (T x) ≤ d := by
    simpa [d] using (h x 0 hx).le
  obtain ⟨A,hA,ha⟩ := active F (d:=d) (fun a => by
    simpa [F,d] using (h 0 a (by simp)).le)
  have hl : 4*A.card + 16*d*d < Fintype.card ι :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hA) _) hn
  obtain ⟨a₀,h₀⟩ := hall
  obtain ⟨L,hdis,hsize,hrow⟩ := light_set T A (d:=d) (by unfold d; omega)
    (fun i => hb _ (by rw [wt_axis]; omega)) hl (by rw [← h₀]; exact ha _)
  obtain ⟨x,hx,hL⟩ := greedy T L d hsize hrow k hb
  obtain ⟨a,hh⟩ := heavy_translate F hf (T x) A ha
  apply (h x a hx).not_ge
  rw [map_add]
  apply (Nat.add_le_add hL hh).trans
  have hj : Disjoint (sites (T x) ∩ L) (sites (T x + F a) ∩ A) :=
    Disjoint.mono inter_subset_right inter_subset_right hdis
  rw [hits,← card_union_of_disjoint hj]
  apply card_le_card
  intro j hmem
  rcases mem_union.mp hmem with hj|hj
  · obtain ⟨hs,hl'⟩ := mem_inter.mp hj
    have hz : F a j = 0 := by
      by_contra he
      exact disjoint_left.mp hdis hl' (ha a (mem_sites.mpr he))
    change j ∈ sites (T x + F a)
    simpa [hz] using mem_sites.mp hs
  · exact (mem_inter.mp hj).1

open scoped Classical in
theorem real_sharp_of_ones {p : Cube κ →ₗ[Bit] Cube ι} (hin : Function.Injective p)
    (hall : ∃ a, p a = fun _ => 1) {k : ℕ}
    (hn : large k (Fintype.card κ) < Fintype.card ι) :
    ∃ f : Cube ι → ℝ, (∀ u, ft f u ≠ 0 ↔ ∃ a, wt (u+p a) ≤ k) ∧
      Obstruction f (2*k+Fintype.card κ) := by
  let w (u : Cube ι) : ℝ := if ∃ a, wt (u+p a) ≤ k then 1 else 0
  let f (x : Cube ι) := ∑ u, w u * ch u x
  have hs (u : Cube ι) : ft f u ≠ 0 ↔ ∃ a, wt (u+p a) ≤ k := by
    unfold f
    rw [ft_synthesis w (fun v => v)]
    simp [w]
  refine ⟨f,hs,lower_of_freq fun T => ?_⟩
  obtain ⟨x,a,hx,h⟩ := heavy_band hin hall hn T
  exact ⟨x+p a,(hs _).mpr ⟨a,by rwa [cancel_pair]⟩,h⟩

theorem real_sharp {B : ι → κ} (hB : Function.Surjective B) {k : ℕ}
    (hn : large k (Fintype.card κ) < Fintype.card ι) :
    ∃ f : Cube ι → ℝ, InBands (blocks B) k f ∧ Obstruction f (2*k+Fintype.card κ) := by
  have hi : Function.Injective (blocks B) := by
    intro a b h
    funext j
    obtain ⟨i,rfl⟩ := hB j
    exact congrFun h i
  obtain ⟨f,hf,h⟩ := real_sharp_of_ones hi ⟨fun _ => 1,rfl⟩ hn
  exact ⟨f,fun u => (hf u).mp,h⟩

theorem ends_real_sharp {k : ℕ} (hn : large k 1 < Fintype.card ι) :
    ∃ f : Cube ι → ℝ, ends k f ∧ Obstruction f (2*k+1) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hn)
  have h : Function.Surjective (fun _ : ι => ()) := fun _ => ⟨i,rfl⟩
  simpa [ends_iff,ones] using real_sharp (k:=k) h (by simpa using hn)

#print axioms real_sharp_of_ones
#print axioms real_sharp
#print axioms ends_real_sharp

end
end Affine.Band
