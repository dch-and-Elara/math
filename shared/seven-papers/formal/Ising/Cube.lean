import Ising.Model
import Mathlib.Data.Finset.Lattice.Fold

namespace Ising

set_option maxHeartbeats 800000

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Finset V} {η : Config V}

def Adj (x : V) (s t : State B η) : Prop := ∀ i, i ≠ x → s.val i = t.val i

noncomputable def osc (f : State B η → ℝ) (x : V) : ℝ := by
  classical
  exact univ.sup' univ_nonempty
    (fun st : State B η × State B η ↦ if Adj x st.1 st.2 then |f st.1 - f st.2| else 0)

lemma diff_le_osc (f : State B η → ℝ) {x : V} {s t : State B η} (h : Adj x s t) :
    |f s - f t| ≤ osc f x := by
  classical
  unfold osc
  simpa only [h, ite_true] using
    (le_sup' (s := univ)
      (fun st : State B η × State B η ↦ if Adj x st.1 st.2 then |f st.1 - f st.2| else 0)
      (mem_univ (s, t)))

lemma osc_nonneg (f : State B η → ℝ) (x : V) : 0 ≤ osc f x :=
  let s : State B η := ⟨η, fun _ _ ↦ rfl⟩
  (abs_nonneg (f s - f s)).trans (diff_le_osc f (x := x) (s := s) (t := s) (fun _ _ ↦ rfl))

lemma osc_le (f : State B η → ℝ) (x : V) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s t, Adj x s t → |f s - f t| ≤ c) : osc f x ≤ c := by
  classical
  apply sup'_le
  intro st _
  split
  · exact h _ _ ‹_›
  · exact hc

lemma osc_smul (f : State B η → ℝ) (x : V) {a : ℝ} (ha : 0 < a) :
    osc (fun s ↦ a * f s) x = a * osc f x := by
  apply le_antisymm
  · apply osc_le _ _ (mul_nonneg ha.le (osc_nonneg f x))
    intro s t h
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (diff_le_osc f h) ha.le
  · rw [mul_comm, ← le_div_iff₀ ha]
    apply osc_le _ _ (div_nonneg (osc_nonneg _ _) ha.le)
    intro s t h
    rw [le_div_iff₀ ha, mul_comm]
    simpa only [← mul_sub, abs_mul, abs_of_pos ha] using
      diff_le_osc (fun t ↦ a * f t) h

def patch (s t : State B η) (A : Finset V) : State B η :=
  ⟨fun i ↦ if i ∈ A then t.val i else s.val i, fun i hi ↦ by
    dsimp only
    split
    · exact t.property i hi
    · exact s.property i hi⟩

lemma patch_adj (s t : State B η) (A : Finset V) (x : V) :
    Adj x (patch s t A) (patch s t (insert x A)) := by
  intro i hi
  simp [patch, hi]

lemma path_sum (f : State B η → ℝ) (s t : State B η) (A : Finset V) :
    |f s - f (patch s t A)| ≤ ∑ i ∈ A, if s.val i ≠ t.val i then osc f i else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h : patch s t ∅ = s := Subtype.ext (by funext i; simp [patch])
    simp [h]
  | @insert x A hx ih =>
    rw [sum_insert hx]
    have hstep : |f (patch s t A) - f (patch s t (insert x A))| ≤
        if s.val x ≠ t.val x then osc f x else 0 := by
      by_cases he : s.val x = t.val x
      · have hp : patch s t A = patch s t (insert x A) := by
          apply Subtype.ext
          funext i
          by_cases hi : i = x
          · subst i; simp [patch, hx, he]
          · exact patch_adj s t A x i hi
        simp [he, hp]
      · simpa [he] using diff_le_osc f (patch_adj s t A x)
    calc
      _ = |(f s - f (patch s t A)) + (f (patch s t A) - f (patch s t (insert x A)))| := by
        congr 1
        ring
      _ ≤ |f s - f (patch s t A)| + |f (patch s t A) - f (patch s t (insert x A))| :=
        abs_add_le _ _
      _ ≤ _ := by linarith

theorem hamming_bound (f : State B η → ℝ) (s t : State B η) :
    |f s - f t| ≤ ∑ i, if s.val i ≠ t.val i then osc f i else 0 := by
  have h : patch s t univ = t := Subtype.ext (by funext i; simp [patch])
  simpa only [h] using path_sum f s t univ

lemma osc_ne_zero_of_not_constant (f : State B η → ℝ)
    (h : ∃ s t, f s ≠ f t) : ∃ x, osc f x ≠ 0 := by
  classical
  by_contra! H
  obtain ⟨s, t, hst⟩ := h
  have hh := hamming_bound f s t
  simp only [H, ite_self, sum_const_zero, abs_nonpos_iff, sub_eq_zero] at hh
  exact hst hh

end Ising
