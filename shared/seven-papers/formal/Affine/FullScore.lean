import Affine.BooleanBlock

open Finset

namespace Affine.FiniteAlphabet.Full

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}
set_option linter.unusedSectionVars false

/-- A strict additive threshold representation of one Boolean rank slice. -/
def Separated (F : (B → Fin n) → ℝ) : Prop :=
  ∃ (w : B → Fin n → ℝ) (c : ℝ), ∀ x,
    (F x = 0 → (∑ i, w i (x i)) < c) ∧ (F x = 1 → c < ∑ i, w i (x i))

theorem separated_fixed (F : (B → Fin n) → ℝ) (hb : BoolValued F) (hs : Separated F)
    (T : (B → Fin n) → B → Fin n) (ht : Function.Injective T)
    (hl : ∀ i x, F (Function.update x i (T x i)) = F x)
    (hi : ∀ i, Function.Injective (fun x => Function.update x i (T x i))) :
    ∀ x, F (T x) = F x := by
  obtain ⟨w,c,hs⟩ := hs
  let S (x : B → Fin n) := (∑ i, w i (x i)) - c
  have hsum (i : B) : ∑ x, F x * w i (T x i) = ∑ x, F x * w i (x i) := by
    let E := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hi i))
    apply Fintype.sum_equiv E
    intro x
    simp [E,hl]
  have he : ∑ x, F x * S (T x) = ∑ x, F x * S x := by
    simp only [S,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm,sum_comm (f := fun x i => F x * w i (x i))]
    simp_rw [hsum]
  let e := Equiv.ofBijective T (Finite.injective_iff_bijective.mp ht)
  have hz : ∑ x, (F (T x) - F x) * S (T x) = 0 := by
    simp only [sub_mul,sum_sub_distrib,he,sub_eq_zero]
    exact Equiv.sum_comp e (fun x => F x * S x)
  have hpos (x) (hx : F (T x) ≠ F x) : 0 < (F (T x) - F x) * S (T x) := by
    rcases hb (T x) with h|h <;> rcases hb x with h'|h' <;> rw [h,h'] at hx ⊢
    · contradiction
    · simp only [zero_sub,neg_one_mul,neg_pos,S,sub_neg]
      exact (hs _).1 h
    · simp only [sub_zero,one_mul,S,sub_pos]
      exact (hs _).2 h
    · contradiction
  have hn (x) : 0 ≤ (F (T x) - F x) * S (T x) := by
    by_cases h : F (T x) = F x
    · simp [h]
    · exact (hpos x h).le
  intro x
  by_contra h
  exact (hpos x h).ne' ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz x (mem_univ x))

private theorem line_cut (G : Fin n → ℝ) (h : Monotone G) :
    ∃ c : ℝ, ∀ t : Fin n, (G t = 0 → (t.val : ℝ) < c) ∧ (G t = 1 → c < t.val) := by
  classical
  let Z := univ.filter (fun t => G t = 0)
  by_cases hz : Z.Nonempty
  · let a := Z.max' hz
    have ha : G a = 0 := (mem_filter.mp (Z.max'_mem hz)).2
    refine ⟨(a.val : ℝ) + 1/2, fun t => ⟨fun ht => ?_,fun ht => ?_⟩⟩
    · have hle : t ≤ a := Z.le_max' t (mem_filter.mpr ⟨mem_univ _,ht⟩)
      have hv : (t.val : ℝ) ≤ a.val := by exact_mod_cast (show t.val ≤ a.val from hle)
      linarith
    · have hlt : a < t := lt_of_not_ge (fun hle => by linarith only [h hle,ha,ht])
      have hv : (a.val : ℝ) + 1 ≤ t.val := by exact_mod_cast (show a.val + 1 ≤ t.val from hlt)
      linarith
  · exact ⟨-1,fun t => ⟨fun ht => (hz ⟨t, mem_filter.mpr ⟨mem_univ _,ht⟩⟩).elim,
      fun _ => by linarith [Nat.cast_nonneg (α := ℝ) t.val]⟩⟩

/-- Every increasing Boolean table on two chains has an additive separating score.
    No estimate on the variance of a rearranged table is required. -/
theorem pair_separated (F : (B → Fin n) → ℝ) (hm : Monotone F)
    {i j : B} (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j) :
    Separated F := by
  let z (u v : Fin n) (k : B) := if k = i then u else v
  have mono (v : Fin n) : Monotone (fun u => F (z u v)) := by
    intro u u' h
    apply hm
    intro k
    by_cases hk : k = i <;> simp [z,hk,h]
  choose c hc using fun v => line_cut _ (mono v)
  let w (k : B) (t : Fin n) : ℝ := if k = i then t.val else -c t
  have hu : (univ : Finset B) = {i,j} := by ext k; simp [hall k]
  refine ⟨w,0,fun x => ?_⟩
  have hx : z (x i) (x j) = x := by
    funext k
    rcases hall k with rfl|rfl <;> simp [z,Ne.symm hij]
  have hh := hc (x j) (x i)
  rw [hx] at hh
  rw [hu,sum_pair hij]
  simp only [w,ite_true,ite_false,Ne.symm hij,← sub_eq_add_neg,sub_neg,sub_pos]
  exact hh

theorem shape_separated [NeZero n] (F : (B → Fin n) → ℝ) (hb : BoolValued F)
    (hm : Monotone F) (hmix : ConstantOnMixedExterior F)
    (h3 : ∀ i j : B, ∃ k, k ≠ i ∧ k ≠ j) : Separated F := by
  classical
  rcases block_boolean_shapes F hm hb hmix h3 with hc|ho|ha
  · rcases hb (fun _ => ⊥) with h|h
    · exact ⟨fun _ _ => 0, 1, fun x => by simp [(hc x _).trans h]⟩
    · exact ⟨fun _ _ => 0, -1, fun x => by simp [(hc x _).trans h]⟩
  · refine ⟨fun _ t => if t = ⊥ then 0 else 1, 1/2, fun x => ?_⟩
    rw [ho]
    by_cases hx : x = fun _ => ⊥
    · subst x; norm_num
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      have hs : (1 : ℝ) ≤ ∑ k, if x k = ⊥ then (0:ℝ) else 1 := by
        simpa only [ite_eq_right (show x i ≠ ⊥ from hi)] using
          single_le_sum (f := fun k => if x k = ⊥ then (0:ℝ) else 1)
            (fun _ _ => by split <;> norm_num) (mem_univ i)
      rw [ite_eq_right hx]
      exact ⟨by norm_num, fun _ => by linarith⟩
  · refine ⟨fun _ t => -(if t = ⊤ then 0 else 1), -1/2, fun x => ?_⟩
    rw [ha,sum_neg_distrib]
    by_cases hx : x = fun _ => ⊤
    · subst x; norm_num
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      have hs : (1 : ℝ) ≤ ∑ k, if x k = ⊤ then (0:ℝ) else 1 := by
        simpa only [ite_eq_right (show x i ≠ ⊤ from hi)] using
          single_le_sum (f := fun k => if x k = ⊤ then (0:ℝ) else 1)
            (fun _ _ => by split <;> norm_num) (mem_univ i)
      rw [ite_eq_right hx]
      exact ⟨fun _ => by linarith, by norm_num⟩

theorem block_fixed [NeZero n] (F : (B → Fin n) → ℝ) (hb : BoolValued F) (hm : Monotone F)
    (hmix : (∀ i j : B, ∃ k, k ≠ i ∧ k ≠ j) → ConstantOnMixedExterior F)
    (T : (B → Fin n) → B → Fin n) (ht : Function.Injective T)
    (hl : ∀ i x, F (Function.update x i (T x i)) = F x)
    (hi : ∀ i, Function.Injective (fun x => Function.update x i (T x i))) :
    ∀ x, F (T x) = F x := by
  by_cases h3 : ∀ i j : B, ∃ k, k ≠ i ∧ k ≠ j
  · exact separated_fixed F hb (shape_separated F hb hm (hmix h3) h3) T ht hl hi
  push Not at h3
  obtain ⟨i,j,hij⟩ := h3
  by_cases e : i = j
  · subst j
    intro x
    have he : T x = Function.update x i (T x i) := by
      funext k
      have hki : k = i := by by_contra h; exact h (hij k h)
      simp [hki]
    exact (congrArg F he).trans (hl i x)
  · exact separated_fixed F hb (pair_separated F hm e (fun k => or_iff_not_imp_left.mpr (hij k))) T ht hl hi

end Affine.FiniteAlphabet.Full

#print axioms Affine.FiniteAlphabet.Full.separated_fixed
#print axioms Affine.FiniteAlphabet.Full.pair_separated
#print axioms Affine.FiniteAlphabet.Full.shape_separated
