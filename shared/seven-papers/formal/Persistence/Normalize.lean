import Persistence.Column

namespace Persistence
open Matrix Filter Set
open scoped Topology BigOperators
noncomputable section

variable {L X I : Type} [Fintype I] [DecidableEq I] [TopologicalSpace X] [CompactSpace X]
variable {B : L → Matrix I I ℝ} {v : X → I → ℝ}
variable (G : Gauge B v) (a : ℕ → L)

omit [DecidableEq I] in
lemma Gauge.uniform (G : Gauge B v) : ∃ C : ℝ, ∀ x, ∑ i, |v x i| ≤ C := by
  have hc : Continuous (fun x => ∑ i, |v x i|) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp G.coord).abs
  obtain ⟨C,hC⟩ := (isCompact_univ.image hc).bddAbove
  exact ⟨C, fun x => hC ⟨x,mem_univ _,rfl⟩⟩

def residual (B : L → Matrix I I ℝ) (v : X → I → ℝ) (a : ℕ → L) (x : ℕ → X) (n : ℕ) : ℝ :=
  min 1 (∑ i, |(B (a n) *ᵥ v (x n)) i - v (x (n+1)) i|)

include G in
theorem normalized (j : I) (hp : 0 < ⨅ n, G.N (col (forward B a n) j)) :
    ∃ y : ℕ → X, (∀ n i, 0 < v (y n) i ↔ 0 < forward B a n i j) ∧
    Tendsto (residual (B:=B) (v:=v) a y) atTop (𝓝 0) := by
  let w (n : ℕ) := col (forward B a n) j
  let m (n) := G.N (w n)
  have hb : BddBelow (range m) := ⟨0,by
    rintro _ ⟨n,rfl⟩
    exact G.nonneg _ (entries G a n j)⟩
  have pos (n) : 0 < m n := hp.trans_le (ciInf_le hb n)
  choose y hy using fun n => G.normalize (w n) (entries G a n j) (pos n)
  have eq (n) : w n = m n • v (y n) := hy n
  refine ⟨y,fun n i => ?_,?_⟩
  · change 0 < _ ↔ 0 < w n i
    rw [eq,Pi.smul_apply,smul_eq_mul]
    exact (mul_pos_iff_of_pos_left (pos n)).symm
  have hprod (n) : B (a n) *ᵥ v (y n) = (m (n+1) / m n) • v (y (n+1)) := by
    have e : B (a n) *ᵥ w n = w (n+1) := rfl
    rw [eq n,eq (n+1),Matrix.mulVec_smul] at e
    rw [div_eq_inv_mul,mul_smul,← e,inv_smul_smul₀ (pos n).ne']
  have conv : Tendsto m atTop (𝓝 (⨅ n, m n)) := tendsto_atTop_ciInf (submass G a j) hb
  have conv' : Tendsto (fun n => m (n+1) / m n) atTop (𝓝 1) := by
    have e := ((tendsto_add_atTop_iff_nat 1).mpr conv).div conv hp.ne'
    rwa [div_self hp.ne'] at e
  obtain ⟨C,hC⟩ := G.uniform
  apply squeeze_zero (fun n => le_min zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (g := fun n => |m (n+1) / m n - 1| * C)
  · intro n
    apply (min_le_right _ _).trans
    simp only [hprod,Pi.smul_apply,smul_eq_mul]
    rw [show (∑ i, |m (n+1) / m n * v (y (n+1)) i - v (y (n+1)) i|) =
        |m (n+1) / m n - 1| * ∑ i, |v (y (n+1)) i| by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [← abs_mul,sub_one_mul])]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · simpa using ((conv'.sub_const 1).abs.mul_const C)

omit [CompactSpace X] in
include G in
lemma col_support (x : ℕ → X) (h : ∀ n, B (a n) *ᵥ v (x n) = v (x (n+1)))
    (j : I) (hj : 0 < v (x 0) j) (n : ℕ) (i : I) (hi : 0 < forward B a n i j) :
    0 < v (x n) i := by
  rw [← evolution a x h n]
  exact (mul_pos hi hj).trans_le (Finset.single_le_sum
    (f := fun r => forward B a n i r * v (x 0) r)
    (fun r _ => mul_nonneg (entries G a n r i) (G.cone _ r)) (Finset.mem_univ j))

end
end Persistence
