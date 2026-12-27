import Network.LanguageGates

namespace Network.Language
open Set Filter MeasureTheory
open scoped _root_.Topology NNReal
noncomputable section

variable {s n : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}
  {X : Type} [TopologicalSpace X] [CompactSpace X]
  {embed : X → Tuples G L d b} (U : Boxes D G d b)

theorem residual_bound (hem : Continuous embed) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : Analog G d b, Good U L f →
      (∀ x v, atPort G L f (embed x) v ∈ U.A v) →
      ∀ x v, ‖formatGraphResidual G L f (embed x) v‖ ≤ M := by
  classical
  have at_v (v : Fin n) : ∃ R : ℝ, 0 ≤ R ∧ ∀ f : Analog G d b, Good U L f →
      (∀ x v, atPort G L f (embed x) v ∈ U.A v) →
      ∀ x, ‖formatGraphResidual G L f (embed x) v‖ ≤ R := by
    by_cases h : ∃ i, G.demand v = some i
    · have ho : L.origin v = none := by
        by_contra hn
        obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hn
        have e := (L.output_wire v i hi).symm.trans h.choose_spec
        cases e
      let raw : X → Block (outputDim G d b v) := fun x => wanted G h.choose_spec (fun j => (embed x j).1)
      have c : Continuous raw := continuous_pi fun _ =>
        (continuous_apply _).comp ((continuous_apply _).comp hem).fst
      obtain ⟨M,hM⟩ := (U.range v).isBounded.exists_norm_le
      obtain ⟨N,hN⟩ := (isCompact_range c).isBounded.exists_norm_le
      refine ⟨max 0 (M+N),le_max_left _ _,?_⟩
      intro f hf ha x
      have hr : formatGraphRun G L f (embed x) v = f v (atPort G L f (embed x) v) := by
        rw [formatGraphRun,dite_eq_left ho];rfl
      rw [formatGraphResidual,dite_eq_left h,hr]
      exact (norm_sub_le _ _).trans ((add_le_add (hM _ ((hf v ho).2 (ha x v)))
        (hN _ (mem_range_self x))).trans (le_max_right _ _))
    · refine ⟨0,le_rfl,fun _ _ _ _ => ?_⟩
      simp [formatGraphResidual,h]
  choose R hR h using at_v
  exact ⟨∑ v, R v,Finset.sum_nonneg (fun i _ => hR i),fun f hf ha x v =>
    (h v f hf ha x).trans (Finset.single_le_sum (fun i _ => hR i) (Finset.mem_univ _))⟩

theorem loss_limit (hem : Continuous embed) {F : ℕ → Analog G d b} {f : Analog G d b}
    (ok : ∀ i, Good U L (F i)) (good : Good U L f)
    (inside : ∀ k x v, atPort G L (F k) (embed x) v ∈ U.A v)
    (cv : Converges U L F f) :
    Continuous (fun x => formatGraphLoss G L f (embed x)) ∧
    TendstoUniformly (fun i x => formatGraphLoss G L (F i) (embed x))
      (fun x => formatGraphLoss G L f (embed x)) atTop := by
  have lip := fun v h => (good v h).1
  have hlim (x : X) (v : Fin n) : atPort G L f (embed x) v ∈ U.A v :=
    (reached (fun i => (U.domain i).isClosed) lip cv (embed x) (fun k => inside k x) v).1
  refine ⟨continuous_loss hem lip hlim,?_⟩
  obtain ⟨M,hM,bd⟩ := residual_bound U hem
  have hu := format_graph_run_uniform G L f F (range embed) U.A U.gain lip
    (fun v hv ε he => by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (cv v hv) ε he] with i hi p hp
      exact (dist_comm _ _).le.trans (hi p hp).le)
    (by rintro k v _ ⟨x,rfl⟩;exact inside k x v)
    (by rintro v _ ⟨x,rfl⟩;exact hlim x v)
  have t := format_graph_loss_uniform G L f F (range embed) hM
    (by rintro k _ ⟨x,rfl⟩;exact bd _ (ok k) (inside k) x)
    (by rintro _ ⟨x,rfl⟩;exact bd _ good hlim x) hu
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t ε he] with i hi x
  exact hi (embed x) (mem_range_self x)

end
#print axioms residual_bound
#print axioms loss_limit
end Network.Language
