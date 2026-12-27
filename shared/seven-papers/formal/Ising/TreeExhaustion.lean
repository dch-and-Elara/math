import Ising.TreeMajority

namespace Ising

open Finset Filter
open scoped Topology
set_option maxHeartbeats 1600000

theorem centered_balls_exhaust (b : ℕ) :
    Monotone (fun r ↦ Set.range (treeBallEmbedding b r)) ∧
    ∀ v : TreeVertex b, ∀ᶠ r in atTop, v ∈ Set.range (treeBallEmbedding b r) := by
  constructor
  · intro r s hrs v hv
    obtain ⟨x, rfl⟩ := hv
    exact treeAddress_complete b s _ ((treeAddress_depth_le b r x).trans hrs)
  · intro v
    exact (eventually_ge_atTop (treeDepth v)).mono fun r hr ↦ treeAddress_complete b r v hr

def sphereAddress (b r : ℕ) : SphereSites b r ↪ TreeVertex b :=
  (sphereEmbedding b r).trans (treeBallEmbedding b (r+1))

lemma word_at_max_depth (b r : ℕ) (x : WordTree b r) (hx : wordDepth b r x = r) :
    ∃ i, leafVertex b r i = x := by
  induction r with
  | zero => exact ⟨x, rfl⟩
  | succ r ih =>
    change PUnit ⊕ (Fin b × WordTree b r) at x
    cases x with
    | inl _ => simp [wordDepth] at hx
    | inr x =>
      obtain ⟨j, y⟩ := x
      obtain ⟨i, hi⟩ := ih y (Nat.succ.inj hx)
      exact ⟨(j, i), by rw [← hi]; rfl⟩

theorem sphereAddress_range (b r : ℕ) :
    Set.range (sphereAddress b r) = {v : TreeVertex b | treeDepth v = r+1} := by
  ext v
  constructor
  · rintro ⟨⟨j,i⟩, rfl⟩
    change treeDepth (treeAddress b (r+1) (sphereEmbedding b r (j,i))) = r+1
    rw [treeAddress_depth]
    exact congrArg Nat.succ (leafVertex_depth b r i)
  · intro hv
    change treeDepth v = r+1 at hv
    obtain ⟨x, rfl⟩ := treeAddress_complete b (r+1) v hv.le
    rw [treeAddress_depth] at hv
    change PUnit ⊕ (Fin (b+1) × WordTree b r) at x
    cases x with
    | inl _ => simp [ballDepth] at hv
    | inr x =>
      obtain ⟨j,y⟩ := x
      obtain ⟨i,hi⟩ := word_at_max_depth b r y (Nat.succ.inj hv)
      exact ⟨(j,i), by rw [← hi]; rfl⟩

/-- The index selected at time n is at most n. No nesting assumption
is needed, only eventual inclusion of each fixed vertex. -/
theorem exhaustion_contains_spheres {b : ℕ} (S : ℕ → Finset (TreeVertex b))
    (hS : ∀ v, ∀ᶠ n in atTop, v ∈ S n) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ n in atTop,
      ∃ e : SphereSites b (r n) ↪ S n, e.trans (treeSubsetEmbed (S n)) = sphereAddress b (r n) := by
  classical
  let good (n k : ℕ) := ∀ i, sphereAddress b k i ∈ S n
  have hgood (k : ℕ) : ∀ᶠ n in atTop, good n k :=
    eventually_all.mpr (fun i ↦ hS (sphereAddress b k i))
  let r (n : ℕ) := Nat.findGreatest (good n) n
  refine ⟨r, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [eventually_ge_atTop k, hgood k] with n hn hg
    exact Nat.le_findGreatest (P := good n) hn hg
  · filter_upwards [hgood 0] with n hn
    have hr : good n (r n) := Nat.findGreatest_spec (P := good n) (Nat.zero_le n) hn
    let e : SphereSites b (r n) ↪ S n :=
      ⟨fun i ↦ ⟨sphereAddress b (r n) i, hr i⟩,
        fun _ _ h ↦ (sphereAddress b (r n)).injective (congrArg Subtype.val h)⟩
    exact ⟨e, rfl⟩

/-- At the KS boundary every exhaustion admits leaf-majority witnesses
with small revealment. The samples use only one complete sphere. -/
theorem freeBroadcast_endpoint_exhaustion (b : ℕ) (hb : 1 < b) (β : ℝ) (hβ : 0 ≤ β)
    (hθ : (b:ℝ)*(Real.tanh β)^2 = 1)
    (hGibbs : FiniteBroadcastGibbs b β hβ) (hK : BallTwoPoint b β hβ)
    (hL : ∀ r, Lebowitz (ballInteraction b r β hβ))
    (S : ℕ → Finset (TreeVertex b)) (hS : ∀ v, ∀ᶠ n in atTop, v ∈ S n) :
    ∃ (r : ℕ → ℕ), Tendsto r atTop atTop ∧ Tendsto (sphereRate b β ∘ r) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ e : SphereSites b (r n) ↪ S n,
        e.trans (treeSubsetEmbed (S n)) = sphereAddress b (r n) ∧
        let μ := treeCylinder (freeBroadcastMeasure b β) (treeSubsetEmbed (S n))
        let q := promoteMask (sphereSample b β (r n)) e
        let f := tiePlusMajority ∘ restrictSpin e
        (∀ x, reveal q x ≤ sphereRate b β (r n)) ∧ (∀ s, f s = 1 ∨ f s = -1) ∧
        9/2048 ≤ jointClue μ q f ∧ 87/256 ≤ variance μ f := by
  obtain ⟨r, hr, hfit⟩ := exhaustion_contains_spheres S hS
  refine ⟨r, hr, (sphereRate_tendsto_zero b hb β hθ).comp hr, ?_⟩
  filter_upwards [hfit] with n hn
  obtain ⟨e, he⟩ := hn
  refine ⟨e, he, reveal_promoteMask_le _ _ (sphereRate_pos b β (r n)).le
    (fun i ↦ (bernoulli_reveal _ _ _ i).le), fun s ↦ tiePlusMajority_boolean _, ?_⟩
  rw [← jointClue_marginal, ← variance_marginal, ← treeCylinder_restrict, he]
  exact freeBroadcast_leaf_majority_reconstruction b hb β hβ hθ hGibbs hK hL (r n)

end Ising
