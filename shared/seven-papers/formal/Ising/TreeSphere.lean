import Ising.InfiniteTree
import Ising.PlanarBulk

namespace Ising

open Finset Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1600000

abbrev SphereSites (b r : ℕ) := Fin (b+1) × Leaves b r

instance decidableLeaves (b : ℕ) : (r : ℕ) → DecidableEq (Leaves b r)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | r+1 => by
    letI := decidableLeaves b r
    exact inferInstanceAs (DecidableEq (Fin b × Leaves b r))

def sphereEmbedding (b r : ℕ) : SphereSites b r ↪ RegularBall b (r+1) where
  toFun x := Sum.inr (x.1, leafVertex b r x.2)
  inj' x y h := by
    have hh : (x.1, leafVertex b r x.2) = (y.1, leafVertex b r y.2) := Sum.inr.inj h
    exact Prod.ext (congrArg (fun z : Fin (b+1) × WordTree b r ↦ z.1) hh)
      ((leafVertex b r).injective (congrArg (fun z : Fin (b+1) × WordTree b r ↦ z.2) hh))

lemma sphereEmbedding_same_branch (b r : ℕ) (i : Fin (b+1)) (x y : Leaves b r) :
    ballDist b (r+1) (sphereEmbedding b r (i,x)) (sphereEmbedding b r (i,y)) =
      leafDistance b r x y := by
  change (if i = i then wordDist b r (leafVertex b r x) (leafVertex b r y) else
    _ + _) = _
  simp [leafVertex_distance]

noncomputable def sphereLaw (b r : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Law (ZeroState (SphereSites b r)) :=
  spinMarginal (zeroLaw (ballInteraction b (r+1) β hβ)) (sphereEmbedding b r)

private noncomputable def imageWeights {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (e : W ↪ V) (x : V) : ℝ := if x ∈ univ.map e then 1 else 0

private lemma linearSpin_imageWeights {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (e : W ↪ V) (s : ZeroState V) :
    linearSpin (imageWeights e) s.val = magnetization (restrictSpin e s) := by
  unfold linearSpin magnetization
  simp only [imageWeights, ite_mul, one_mul, zero_mul, ← sum_filter]
  have he : univ.filter (fun x : V ↦ x ∈ (univ : Finset W).map e) = (univ : Finset W).map e := by
    ext x
    simp
  rw [he, sum_map]
  rfl

lemma sphere_mean (b r : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    (sphereLaw b r β hβ).mean magnetization = 0 := by
  unfold sphereLaw spinMarginal
  rw [Law.push_mean]
  unfold magnetization
  rw [Law.mean_sum]
  exact sum_eq_zero fun x _ ↦ zeroField_mean_spin _ _

lemma sphere_moment₂ (b r : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    (sphereLaw b r β hβ).mean (fun s ↦ (magnetization s)^2) =
      ∑ i : SphereSites b r, ∑ j : SphereSites b r,
        corr (ballInteraction b (r+1) β hβ) (sphereEmbedding b r i) (sphereEmbedding b r j) := by
  rw [← show variance (sphereLaw b r β hβ) magnetization =
    (sphereLaw b r β hβ).mean (fun s ↦ (magnetization s)^2) by simp [variance, center, sphere_mean]]
  unfold sphereLaw
  rw [variance_marginal]
  change variance (zeroLaw (ballInteraction b (r+1) β hβ))
    (fun s ↦ ∑ i : SphereSites b r, spin (s.val (sphereEmbedding b r i))) = _
  rw [variance_sum_spins]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold spinCov spinMean
  rw [show (zeroLaw _).mean (fun s ↦ spin (s.val (sphereEmbedding b r i))) = 0 from
    zeroField_mean_spin _ _, zero_mul, sub_zero]
  rfl

theorem sphere_moment₂_critical (b r : ℕ) (_hb : 1 < b) (β : ℝ) (hβ : 0 ≤ β)
    (hθ : (b:ℝ)*(Real.tanh β)^2 = 1) (hK : BallTwoPoint b β hβ) :
    let N := (Fintype.card (SphereSites b r) : ℝ)
    N*(1+(r:ℝ)*(((b-1:ℕ):ℝ)*(Real.tanh β)^2)) ≤
      (sphereLaw b r β hβ).mean (fun s ↦ (magnetization s)^2) := by
  dsimp only
  rw [sphere_moment₂]
  let θ := Real.tanh β
  have hθn : 0 ≤ θ := by
    unfold θ
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  let C := 1+(r:ℝ)*(((b-1:ℕ):ℝ)*θ^2)
  have hrow (x : SphereSites b r) : C ≤ ∑ y : SphereSites b r, θ ^
      ballDist b (r+1) (sphereEmbedding b r x) (sphereEmbedding b r y) := by
    obtain ⟨i,s⟩ := x
    rw [Fintype.sum_prod_type]
    apply le_trans _ (single_le_sum (f := fun j ↦ ∑ y : Leaves b r,
      θ ^ ballDist b (r+1) (sphereEmbedding b r (i,s)) (sphereEmbedding b r (j,y)))
      (fun j _ ↦ sum_nonneg fun y _ ↦ pow_nonneg hθn _) (mem_univ i))
    change C ≤ ∑ y : Leaves b r, θ ^
      ballDist b (r+1) (sphereEmbedding b r (i,s)) (sphereEmbedding b r (i,y))
    simp only [sphereEmbedding_same_branch]
    change C ≤ leafRow b r θ s
    rw [leaf_row_critical b r θ hθ s]
  have hKr : ∀ x y, corr (ballInteraction b (r+1) β hβ) x y = θ ^ ballDist b (r+1) x y :=
    hK (r+1)
  simp_rw [hKr]
  change (Fintype.card (SphereSites b r):ℝ)*C ≤ _
  have hs := sum_le_sum fun x (_ : x ∈ (univ : Finset (SphereSites b r))) ↦ hrow x
  simpa [sum_const, nsmul_eq_mul] using hs

theorem sphere_moment₄ (b r : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hL : Lebowitz (ballInteraction b (r+1) β hβ)) :
    (sphereLaw b r β hβ).mean (fun s ↦ (magnetization s)^4) ≤
      3 * ((sphereLaw b r β hβ).mean (fun s ↦ (magnetization s)^2))^2 := by
  let e := sphereEmbedding b r
  have hn (x : RegularBall b (r+1)) : 0 ≤ imageWeights e x := by
    unfold imageWeights
    split <;> norm_num
  have h := linearSpin_fourth (ballInteraction b (r+1) β hβ) hL hn
  rw [corr_quad] at h
  simp only [linearSpin_imageWeights] at h
  simpa only [sphereLaw, spinMarginal, Law.push_mean, e] using h

lemma sphere_tail_symm (b r : ℕ) (β : ℝ) (hβ : 0 ≤ β) (a : ℝ) :
    (sphereLaw b r β hβ).prob (fun s ↦ a ≤ magnetization s) =
      (sphereLaw b r β hβ).prob (fun s ↦ magnetization s ≤ -a) := by
  classical
  have h := linearSpin_tail_symm (ballInteraction b (r+1) β hβ) (imageWeights (sphereEmbedding b r)) a
  unfold Law.prob at h ⊢
  simpa only [sphereLaw, spinMarginal, Law.push_mean, linearSpin_imageWeights] using h

end Ising
