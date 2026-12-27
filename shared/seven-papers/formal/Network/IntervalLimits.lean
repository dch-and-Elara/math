import Network.IntervalDigits
import Network.Robust
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Maps.Proper.Basic

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s d b : ℕ} {S : SideInfo s}

/-- Simultaneous exact recovery almost surely under the product of the scalar law. -/
def IndexAEExact (μ : Measure ℝ) (f : IndexCode S d b ℝ ℝ) : Prop :=
  ∀ᵐ x ∂iidSource μ (fun _ : Fin s => d), ∀ i, f.decode i (f.send x, fun j => x j) = x i

theorem iid_mem_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {D : Fin s → ℕ} (x : Source D) (hx : Supported μ.support x) :
    x ∈ (iidSource μ D).support := by
  apply Metric.nhds_basis_ball.mem_measureSupport.mpr
  intro r hr
  rw [iidSource, ball_pi x hr, Measure.pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [ball_pi (x i) hr, Measure.pi_pi]
  apply Finset.prod_ne_zero_iff.mpr
  exact fun k _ => (Measure.mem_support_iff_forall _ |>.mp
    (hx i k) _ (Metric.ball_mem_nhds _ hr)).ne'

/-- Project a closed simultaneous-recovery relation along a compact broadcast box.
    The conclusion only supplies a possible broadcast for each support tuple.
    No continuity or measurable selection of the new sender is needed. -/
theorem decoder_broadcast_on_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ.support = Icc 0 1) (f : IndexCode S d b ℝ ℝ) (hf : IndexAEExact μ f)
    {R : ℝ} (hb : EncoderBound f R) {L : NNReal} (hL : DecoderGains f L)
    (x : Fin s → Block d) (hx : ∀ i k, x i k ∈ Icc (0 : ℝ) 1) :
    ∃ w : Block b, (∀ k, |w k| ≤ R) ∧ ∀ i, f.decode i (w, fun j => x j) = x i := by
  let Box := Fin b → ↥(Icc (-R) R)
  let X := Fin s → Block d
  let rel := {z : X × Box | ∀ i,
    f.decode i (fun k => (z.2 k).val, fun j => z.1 j) = z.1 i}
  have hclosed : IsClosed rel := by
    unfold rel
    rw [ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_eq
    · exact (hL i).continuous.comp (show Continuous (fun z : X × Box =>
        ((fun k => (z.2 k).val), fun j : S i => z.1 j)) from by fun_prop)
    · exact (continuous_apply i).comp continuous_fst
  have hproj := isClosedMap_fst_of_compactSpace rel hclosed
  have hsupport : μ (Icc 0 1)ᶜ = 0 := by rw [← hμ]; exact Measure.measure_compl_support
  have hgood : Prod.fst '' rel ∈ ae (iidSource μ (fun _ : Fin s => d)) := by
    filter_upwards [hf, ae_supported_iid (d := fun _ : Fin s => d)
      measurableSet_Icc hsupport] with y hy hy'
    exact ⟨(y, fun k => ⟨f.send y k, abs_le.mp (hb y hy' k)⟩), hy, rfl⟩
  have hs : x ∈ (iidSource μ (fun _ : Fin s => d)).support :=
    iid_mem_support x (by rw [hμ]; exact hx)
  obtain ⟨⟨y,w⟩, hw, hxy⟩ := Measure.support_subset_of_isClosed hproj hgood hs
  change y = x at hxy
  subst y
  exact ⟨fun k => (w k).val, fun k => abs_le.mpr (w k).property, hw⟩

/-- 608 §2.2. Full support and simultaneous a.s. exact recovery suffice for the
    zero-error binary lower bound, even with discontinuous encoders. -/
theorem decoder_only_ae_converse {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ.support = Icc 0 1) (hd : 0 < d) (f : IndexCode S d b ℝ ℝ)
    (hf : IndexAEExact μ f) {R : ℝ} (hR : 0 ≤ R) (hb : EncoderBound f R)
    {L : NNReal} (hL : DecoderGains f L) : (b : ℝ)/d ∈ IndexBinaryRegion S := by
  classical
  have hex (x : Fin s → Block d) :
      ∃ w : Block b, (∀ i k, x i k ∈ Icc (0 : ℝ) 1) →
        (∀ k, |w k| ≤ R) ∧ ∀ i, f.decode i (w, fun j => x j) = x i := by
    by_cases hx : ∀ i k, x i k ∈ Icc (0 : ℝ) 1
    · obtain ⟨w, hw⟩ := decoder_broadcast_on_support hμ f hf hb hL x hx
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose send hsend using hex
  exact decoder_only_exact_converse hd ⟨send,f.decode⟩ (fun x hx => (hsend x hx).2)
    hR (fun x hx => (hsend x hx).1) hL

#print axioms Network.decoder_only_ae_converse

/-- The two bounds are chosen before the block sequence and kept throughout. -/
def IndexDecoderLimits (S : SideInfo s)
    (success : ∀ {d b : ℕ}, IndexCode S d b ℝ ℝ → Prop) : Set ℝ :=
  {r | ∃ (R : ℝ) (L : NNReal) (d b : ℕ → ℕ) (f : ∀ j, IndexCode S (d j) (b j) ℝ ℝ),
    0 ≤ R ∧ (∀ j, 0 < d j) ∧ Tendsto d atTop atTop ∧
    (∀ j, Measurable (f j).send ∧ EncoderBound (f j) R ∧ DecoderGains (f j) L ∧ success (f j)) ∧
    Tendsto (fun j => (b j : ℝ)/d j) atTop (𝓝 r)}

theorem index_parallel_bounds (f : IndexCode S d b ℝ ℝ) (hf : IndexExact (Icc 0 1) f)
    (hm : Measurable f.send) {R : ℝ} (hb : EncoderBound f R) {L : NNReal}
    (hL : DecoderGains f L) (k : ℕ) :
    ∃ g : IndexCode S (k*d) (k*b) ℝ ℝ,
      Measurable g.send ∧ EncoderBound g R ∧ DecoderGains g L ∧ IndexExact (Icc 0 1) g := by
  let part (x : Fin s → Block (k*d)) (j : Fin k) (i : Fin s) (l : Fin d) :=
    x i (finProdFinEquiv (j,l))
  let slice (i : Fin s) (j : Fin k) (z : Block (k*b) × (↥(S i) → Block (k*d))) :
      Block b × (↥(S i) → Block d) :=
    (fun u => z.1 (finProdFinEquiv (j,u)), fun a u => z.2 a (finProdFinEquiv (j,u)))
  let g : IndexCode S (k*d) (k*b) ℝ ℝ :=
    ⟨fun x l => let (j,t) := finProdFinEquiv.symm l; f.send (part x j) t,
      fun i z l => let (j,t) := finProdFinEquiv.symm l; f.decode i (slice i j z) t⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · apply Measurable.of_eval
    intro l
    obtain ⟨⟨j,t⟩, rfl⟩ := finProdFinEquiv.surjective l
    simp only [g, Equiv.symm_apply_apply]
    exact (measurable_pi_apply t).comp (hm.comp (show Measurable (fun x => part x j) from
      Measurable.of_eval fun i => Measurable.of_eval fun u =>
        (measurable_pi_apply (finProdFinEquiv (j,u))).comp (measurable_pi_apply i)))
  · intro x hx l
    obtain ⟨⟨j,t⟩, rfl⟩ := finProdFinEquiv.surjective l
    simp only [g, Equiv.symm_apply_apply]
    exact hb (part x j) (fun i u => hx i _) t
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mpr
    intro l
    obtain ⟨⟨j,t⟩, rfl⟩ := finProdFinEquiv.surjective l
    simp only [g, Equiv.symm_apply_apply]
    have h : dist (slice i j x) (slice i j y) ≤ dist x y := by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · apply (dist_pi_le_iff dist_nonneg).mpr
        intro u
        exact (dist_le_pi_dist x.1 y.1 _).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
      · apply (dist_pi_le_iff dist_nonneg).mpr
        intro a
        apply (dist_pi_le_iff dist_nonneg).mpr
        intro u
        exact (dist_le_pi_dist (x.2 a) (y.2 a) _).trans
          ((dist_le_pi_dist x.2 y.2 a).trans (by rw [Prod.dist_eq]; exact le_max_right _ _))
    exact (dist_le_pi_dist _ _ t).trans (((hL i).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left h L.coe_nonneg))
  · intro x hx i
    funext l
    obtain ⟨⟨j,t⟩, rfl⟩ := finProdFinEquiv.surjective l
    simp only [g, slice, Equiv.symm_apply_apply]
    exact congrFun (hf (part x j) (fun a u => hx a _) i) t

theorem decoder_rates_subset_limits (S : SideInfo s) :
    IndexDecoderRates S ⊆ IndexDecoderLimits S (fun f => IndexExact (Icc 0 1) f) := by
  rintro _ ⟨d,b,hd,f,R,L,hR,hf,hm,hb,hL,rfl⟩
  let k (j : ℕ) := j+1
  choose g hg using fun j => index_parallel_bounds f hf hm hb hL (k j)
  refine ⟨R,L,fun j => k j*d,fun j => k j*b,g,hR,fun j => Nat.mul_pos (Nat.succ_pos _) hd,
    ?_,hg,?_⟩
  · exact tendsto_atTop_mono (fun j => show j ≤ k j*d from
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hd)) tendsto_id
  · have he (j : ℕ) : ((k j*b : ℕ) : ℝ) / ((k j*d : ℕ) : ℝ) = (b : ℝ)/d := by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left]
      exact_mod_cast Nat.succ_ne_zero j
    simp only [he, tendsto_const_nhds]

theorem decoder_only_interval_limits (S : SideInfo s) :
    closure (IndexDecoderLimits S (fun f => IndexExact (Icc 0 1) f)) = IndexBinaryRegion S := by
  rw [← decoder_only_interval_exact_region]
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro r ⟨R,L,d,b,f,hR,hd,_,hg,hr⟩
    apply mem_closure_of_tendsto hr
    exact Eventually.of_forall fun j => ⟨d j,b j,hd j,f j,R,L,hR,(hg j).2.2.2,
      (hg j).1,(hg j).2.1,(hg j).2.2.1,rfl⟩
  · exact closure_mono (decoder_rates_subset_limits S)

/-- The a.s. and everywhere versions have the same closed rate set with fixed
    encoder range and fixed decoder gains along each sequence. -/
theorem decoder_only_interval_ae_limits (S : SideInfo s) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ.support = Icc 0 1) :
    closure (IndexDecoderLimits S (fun f => IndexAEExact μ f)) = IndexBinaryRegion S := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro r ⟨R,L,d,b,f,hR,hd,_,hg,hr⟩
    apply isClosed_closure.mem_of_tendsto hr
    exact Eventually.of_forall fun j => decoder_only_ae_converse hμ (hd j) (f j)
      (hg j).2.2.2 hR (hg j).2.1 (hg j).2.2.1
  · rw [← decoder_only_interval_limits]
    apply closure_mono
    rintro r ⟨R,L,d,b,f,hR,hd,ht,hg,hr⟩
    refine ⟨R,L,d,b,f,hR,hd,ht,fun j => ⟨(hg j).1,(hg j).2.1,(hg j).2.2.1,?_⟩,hr⟩
    have hs : μ (Icc 0 1)ᶜ = 0 := by rw [← hμ]; exact Measure.measure_compl_support
    exact (ae_supported_iid (d := fun _ : Fin s => d j) measurableSet_Icc hs).mono
      (fun x hx => (hg j).2.2.2 x hx)

#print axioms Network.decoder_only_interval_limits
#print axioms Network.decoder_only_interval_ae_limits

end Network
