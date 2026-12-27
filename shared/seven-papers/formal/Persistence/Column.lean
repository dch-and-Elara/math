import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

namespace Persistence
open Matrix Filter Set
open scoped Topology BigOperators
noncomputable section

variable {L X I : Type} [Fintype I] [DecidableEq I] [TopologicalSpace X]
variable {B : L → Matrix I I ℝ} {v : X → I → ℝ}

structure Gauge (B : L → Matrix I I ℝ) (v : X → I → ℝ) where
  N : (I → ℝ) → ℝ
  continuous : Continuous N
  coord : Continuous v
  zero : N 0 = 0
  pos : ∀ y, 0 ≤ y → y ≠ 0 → 0 < N y
  scale : ∀ y, 0 ≤ y → ∀ c : ℝ, 0 ≤ c → N (c • y) = c * N y
  unit : ∀ x, N (v x) = 1
  cone : ∀ x, 0 ≤ v x
  onto : ∀ y, 0 ≤ y → N y = 1 → ∃ x, v x = y
  matrix : ∀ l i j, 0 ≤ B l i j
  decreases : ∀ l y, 0 ≤ y → N (B l *ᵥ y) ≤ N y

variable (G : Gauge B v)

omit [DecidableEq I] in
lemma Gauge.nonneg (y) (h : 0 ≤ y) : 0 ≤ G.N y := by
  by_cases e : y = 0
  · rw [e,G.zero]
  · exact (G.pos y h e).le

omit [DecidableEq I] in
lemma Gauge.normalize (y) (h : 0 ≤ y) (hy : 0 < G.N y) :
    ∃ x, y = G.N y • v x := by
  have hin : 0 ≤ (G.N y)⁻¹ := inv_nonneg.mpr hy.le
  obtain ⟨x,hx⟩ := G.onto ((G.N y)⁻¹ • y) (smul_nonneg hin h)
    (by rw [G.scale y h _ hin,inv_mul_cancel₀ hy.ne'])
  exact ⟨x,by rw [hx,smul_smul,mul_inv_cancel₀ hy.ne',one_smul]⟩

omit [DecidableEq I] in
lemma Gauge.bound [CompactSpace X] (i : I) :
    ∃ C : ℝ, ∀ y, 0 ≤ y → y i ≤ G.N y * C := by
  obtain ⟨C,hC⟩ := (isCompact_univ.image ((continuous_apply i).comp G.coord)).bddAbove
  refine ⟨C,fun y h => ?_⟩
  by_cases e : y = 0
  · simp [e,G.zero]
  have hy := G.pos y h e
  obtain ⟨x,hx⟩ := G.normalize y h hy
  calc
    _ = G.N y * v x i := congrFun hx i
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC ⟨x,mem_univ _,rfl⟩) hy.le

def forward (B : L → Matrix I I ℝ) (a : ℕ → L) : ℕ → Matrix I I ℝ
  | 0 => 1
  | n+1 => B (a n) * forward B a n

abbrev col (M : Matrix I I ℝ) (j : I) := fun i => M i j
variable (a : ℕ → L)

include G in
lemma entries (n : ℕ) (j : I) : 0 ≤ col (forward B a n) j := by
  induction n with
  | zero => intro i; simp [forward,col,Matrix.one_apply]; split <;> simp
  | succ n ih =>
    intro i
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (G.matrix _ i k) (ih k))

omit [TopologicalSpace X] in
lemma evolution (x : ℕ → X) (h : ∀ n, B (a n) *ᵥ v (x n) = v (x (n+1))) (n : ℕ) :
    forward B a n *ᵥ v (x 0) = v (x n) := by
  induction n with
  | zero => simp [forward]
  | succ n ih => rw [forward,← Matrix.mulVec_mulVec,ih,h]

lemma submass (j : I) : Antitone (fun n => G.N (col (forward B a n) j)) := by
  apply antitone_nat_of_succ_le
  intro n
  exact G.decreases _ _ (entries G a n j)

theorem persistent [CompactSpace X] (x : ℕ → X)
    (h : ∀ n, B (a n) *ᵥ v (x n) = v (x (n+1))) :
    ∃ j : I, 0 < v (x 0) j ∧ 0 < ⨅ n, G.N (col (forward B a n) j) := by
  by_contra! hn
  have vanishes (i j : I) :
      Tendsto (fun n => forward B a n i j * v (x 0) j) atTop (𝓝 0) := by
    by_cases hpos : 0 < v (x 0) j
    · have low : 0 ≤ ⨅ n, G.N (col (forward B a n) j) :=
        le_ciInf fun n => G.nonneg _ (entries G a n j)
      have down := tendsto_atTop_ciInf (submass G a j)
        (show BddBelow (range fun n => G.N (col (forward B a n) j)) from
          ⟨0, by rintro _ ⟨n,rfl⟩; exact G.nonneg _ (entries G a n j)⟩)
      rw [le_antisymm (hn j hpos) low] at down
      obtain ⟨C,hC⟩ := G.bound i
      have hcol : Tendsto (fun n => forward B a n i j) atTop (𝓝 0) := by
        apply squeeze_zero (fun n => entries G a n j i) (fun n => hC _ (entries G a n j))
        simpa using down.mul_const C
      simpa using hcol.mul_const (v (x 0) j)
    · have e : v (x 0) j = 0 := le_antisymm (le_of_not_gt hpos) (G.cone _ j)
      simp [e]
  have lim : Tendsto (fun n => v (x n)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have t := tendsto_finsetSum Finset.univ (fun j _ => vanishes i j)
    have e (n) : (∑ j, forward B a n i j * v (x 0) j) = v (x n) i :=
      congrFun (evolution a x h n) i
    simpa only [Finset.sum_const_zero,e,Pi.zero_apply] using t
  have hu := (G.continuous.tendsto 0).comp lim
  simp only [Function.comp_def, G.unit, G.zero] at hu
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hu)

end
end Persistence
