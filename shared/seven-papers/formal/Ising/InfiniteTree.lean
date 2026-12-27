import Ising.Broadcast

namespace Ising

open Finset Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1600000

private lemma finite_jointClue_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (μ : Law (ZeroState V)) (q : Law (Finset V)) (f : ZeroState V → ℝ) :
    0 ≤ jointClue μ q f := by
  apply q.mean_nonneg
  intro U
  apply div_nonneg _ (variance_nonneg μ f)
  apply μ.mean_nonneg
  intro s
  exact sq_nonneg _

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {b : ℕ}

def treeRead (e : X ↪ TreeVertex b) (s : Config (TreeVertex b)) : ZeroState X :=
  ⟨fun x ↦ s (e x), fun _ h ↦ False.elim (notMem_empty _ h)⟩

lemma treeRead_measurable (e : X ↪ TreeVertex b) : Measurable (treeRead e) :=
  (measurable_coord_restrict e).subtype_mk

noncomputable def treeCylinder (ν : Measure (Config (TreeVertex b))) [IsProbabilityMeasure ν]
    (e : X ↪ TreeVertex b) : Law (ZeroState X) :=
  letI := (Measure.isProbabilityMeasure_map_iff (treeRead_measurable e).aemeasurable).2
    (inferInstance : IsProbabilityMeasure ν)
  Law.ofMeasure (ν.map (treeRead e))

theorem treeCylinder_restrict (ν : Measure (Config (TreeVertex b))) [IsProbabilityMeasure ν]
    (e : X ↪ Y) (d : Y ↪ TreeVertex b) :
    treeCylinder ν (e.trans d) = spinMarginal (treeCylinder ν d) e := by
  have hr : Measurable (restrictSpin e) := measurable_of_finite _
  let _ : IsProbabilityMeasure (ν.map (treeRead d)) :=
    (Measure.isProbabilityMeasure_map_iff (treeRead_measurable d).aemeasurable).2 inferInstance
  have h := Law.ofMeasure_map (ν.map (treeRead d)) hr
  apply Law.ext_mass
  intro x
  have hx := congrArg (fun μ : Law (ZeroState X) ↦ μ.mass x) h
  change (((ν.map (treeRead d)).map (restrictSpin e)) {x}).toReal = _ at hx
  rw [Measure.map_map hr (treeRead_measurable d)] at hx
  exact hx

theorem freeBroadcast_ball_law (b r : ℕ) (β : ℝ) :
    treeCylinder (freeBroadcastMeasure b β) (treeBallEmbedding b r) =
      (finiteNoiseLaw b r β).push (finiteBroadcast b r) := by
  let e := treeBallEmbedding b r
  let readNoise (s : Config (TreeVertex b)) (v : RegularBall b r) := s (e v)
  have hr : Measurable readNoise := measurable_coord_restrict e
  have hf : Measurable (finiteBroadcast b r) := measurable_of_finite _
  have he : treeRead e ∘ broadcastSpin = finiteBroadcast b r ∘ readNoise := by
    funext s
    exact Subtype.ext (restrict_broadcastSpin b r s)
  let _ : IsProbabilityMeasure ((treeNoise b β).map readNoise) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (((treeNoise b β).map readNoise).map (finiteBroadcast b r)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have h : ((freeBroadcastMeasure b β).map (treeRead e)) =
      (((treeNoise b β).map readNoise).map (finiteBroadcast b r)) := by
    unfold freeBroadcastMeasure
    rw [Measure.map_map (treeRead_measurable e) (broadcastSpin_measurable b),
      Measure.map_map hf hr, he]
  have ht := Law.ofMeasure_map ((treeNoise b β).map readNoise) hf
  have hn : Law.ofMeasure ((treeNoise b β).map readNoise) = finiteNoiseLaw b r β :=
    finiteNoiseLaw_of_product b r β
  rw [hn] at ht
  apply Law.ext_mass
  intro x
  have hh := congrArg (fun μ : Law (ZeroState (RegularBall b r)) ↦ μ.mass x) ht
  change (((freeBroadcastMeasure b β).map (treeRead e)) {x}).toReal = _
  rw [h]
  exact hh

/-- Finite broadcast representation of free zero-field nearest-neighbor
Ising on a tree. This external interface is only the finite Gibbs/broadcast
identification of Evans–Kenyon–Peres–Schulman. The infinite measure and its
projection equalities are constructed here. -/
def FiniteBroadcastGibbs (b : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Prop :=
  ∀ r, (finiteNoiseLaw b r β).push (finiteBroadcast b r) =
    zeroLaw (ballInteraction b r β hβ)

theorem freeBroadcast_ball_gibbs (b r : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hb : FiniteBroadcastGibbs b β hβ) :
    treeCylinder (freeBroadcastMeasure b β) (treeBallEmbedding b r) =
      zeroLaw (ballInteraction b r β hβ) :=
  (freeBroadcast_ball_law b r β).trans (hb r)

def treeSubsetEmbed (S : Finset (TreeVertex b)) : S ↪ TreeVertex b :=
  Function.Embedding.subtype (fun x ↦ x ∈ S)

theorem freeBroadcast_finite_projection (b : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hb : FiniteBroadcastGibbs b β hβ) (S : Finset (TreeVertex b)) :
    ∃ (r : ℕ) (e : S ↪ RegularBall b r),
      (∀ x : S, treeAddress b r (e x) = x.val) ∧
      treeCylinder (freeBroadcastMeasure b β) (treeSubsetEmbed S) =
        spinMarginal (zeroLaw (ballInteraction b r β hβ)) e := by
  obtain ⟨r, e, he⟩ := tree_finite_subset_fits b S
  refine ⟨r, e, he, ?_⟩
  have hE : e.trans (treeBallEmbedding b r) = treeSubsetEmbed S := by
    ext x
    exact he x
  rw [← hE, treeCylinder_restrict, freeBroadcast_ball_gibbs b r β hβ hb]

theorem freeBroadcast_strict_bound (b : ℕ) (hb : 1 ≤ b) (β : ℝ) (hβ : 0 ≤ β)
    (hGibbs : FiniteBroadcastGibbs b β hβ) (hK : BallTwoPoint b β hβ)
    (hSub : Real.tanh β * Real.sqrt b < 1)
    (hd : ∀ r, DSS (ballInteraction b r β hβ))
    (hc : ∀ r, MonotoneBoundaryCoupling (ballInteraction b r β hβ))
    (S : Finset (TreeVertex b)) (q : Law (Finset S)) (f : ZeroState S → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmax : ∀ x, reveal q x ≤ δ) :
    jointClue (treeCylinder (freeBroadcastMeasure b β) (treeSubsetEmbed S)) q f ≤
      min 1 (δ * ballStrictBound b (Real.tanh β)) := by
  obtain ⟨r, e, _, he⟩ := freeBroadcast_finite_projection b β hβ hGibbs S
  rw [he, jointClue_marginal]
  exact regular_ball_strict_clue b r hb β hβ hK hSub (hd r) (hc r) 0 (promoteMask q e)
    (f ∘ restrictSpin e) hδ (reveal_promoteMask_le q e hδ hmax)

/-- This result needs no connectedness or nesting of the finite supports;
in particular it applies to every exhaustion of the infinite tree. -/
theorem freeBroadcast_arbitrary_exhaustion_vanishing (b : ℕ) (hb : 1 ≤ b) (β : ℝ)
    (hβ : 0 ≤ β) (hGibbs : FiniteBroadcastGibbs b β hβ) (hK : BallTwoPoint b β hβ)
    (hSub : Real.tanh β * Real.sqrt b < 1)
    (hd : ∀ r, DSS (ballInteraction b r β hβ))
    (hc : ∀ r, MonotoneBoundaryCoupling (ballInteraction b r β hβ))
    (S : ℕ → Finset (TreeVertex b)) (q : ∀ n, Law (Finset (S n))) (f : ∀ n, ZeroState (S n) → ℝ)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hn : ∀ n, 0 ≤ δ n)
    (hmax : ∀ n x, reveal (q n) x ≤ δ n) :
    Tendsto (fun n ↦ jointClue (treeCylinder (freeBroadcastMeasure b β) (treeSubsetEmbed (S n)))
      (q n) (f n)) atTop (𝓝 0) := by
  have hlim := hδ.mul (tendsto_const_nhds (x := ballStrictBound b (Real.tanh β)))
  rw [zero_mul] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · apply Eventually.of_forall
    intro n
    exact finite_jointClue_nonneg (treeCylinder (freeBroadcastMeasure b β) (treeSubsetEmbed (S n)))
      (q n) (f n)
  · exact Eventually.of_forall fun n ↦
      (freeBroadcast_strict_bound b hb β hβ hGibbs hK hSub hd hc (S n) (q n) (f n)
        (hn n) (hmax n)).trans (min_le_right _ _)

end Ising
