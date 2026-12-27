import Network.SourcePacking

namespace Network.Source
open MeasureTheory
open scoped ENNReal

variable {s : ℕ} {S : SideInfo s} {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}

structure IndexBound (S : SideInfo s) (P : Source d → Prop) {w : ℕ}
    (f : Source d → Block w) (C : ℝ) : Prop where
  enc : ∀ x y, P x → P y → dist (f x) (f y) ≤ C * dist x y
  dec : ∀ x y, P x → P y → ∀ i, ∀ D : ℝ, dist (f x) (f y) ≤ D →
    (∀ j ∈ S i, dist (x j) (y j) ≤ D) → dist (x i) (y i) ≤ C * D

theorem exact_index_bound {A : Set ℝ} {g : Analog (indexDAG S) d b} {L : Fin (s+1) → NNReal}
    (hg : Exact (indexDAG S) A g) (hl : Gains (indexDAG S) L g) {C : ℝ}
    (hc : ∀ v, (L v:ℝ) ≤ C) :
    IndexBound S (Supported A) (w := b 0) (fun x => run (indexDAG S) g x 0) C := by
  let G := indexDAG S
  have h (v : Fin (s+1)) (x y : Source d) {D : ℝ} (hD : 0 ≤ D)
      (hr : ∀ i ∈ G.raw v, dist (x i) (y i) ≤ D)
      (hw : ∀ j ∈ G.incoming v, dist (run G g x j) (run G g y j) ≤ D) :
      dist (run G g x v) (run G g y v) ≤ C * D := by
    rw [run_ports,run_ports G g y]
    apply ((hl v).dist_le_mul _ _).trans
    refine mul_le_mul (hc v) ?_ dist_nonneg ((L v).coe_nonneg.trans (hc v))
    rw [Prod.dist_eq]
    exact max_le ((dist_pi_le_iff hD).mpr fun i => hr i i.property)
      ((dist_pi_le_iff hD).mpr fun j => hw j j.property)
  constructor
  · intro x y _ _
    exact h 0 x y dist_nonneg (fun i _ => dist_le_pi_dist _ _ i)
      (fun i hi => by simp [G,indexDAG] at hi)
  · intro x y hx hy i D hw hr
    have hi : G.demand i.succ = some i := by simp [G,indexDAG]
    have hu := h i.succ x y (dist_nonneg.trans hw) (by simpa [G,indexDAG] using hr)
      (fun j hj => by
        have he : j = 0 := by simpa [G,indexDAG] using hj
        subst j; exact hw)
    change Exact G A g at hg
    rw [hg x hx _ i hi,hg y hy _ i hi] at hu
    exact hu

theorem bounded_index_code {A : Set ℝ} (hA : MeasurableSet A)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ Aᶜ = 0)
    {R : ℝ} (hR : 0 ≤ R) (hr : ∀ x ∈ A, |x| ≤ R)
    {B : Set (Source d)} (hB : MeasurableSet B)
    {w : ℕ} {f : Source d → Block w} {C : NNReal}
    (hf : IndexBound S (fun x => Supported A x ∧ x ∉ B) f C) :
    let G := indexDAG S
    ∃ g : Analog G d (fun _ => w), Gains G (fun _ => C) g ∧
      normalizedMSE G μ g ≤ (Fintype.card (DemandGate G) : ℝ≥0∞) *
        ENNReal.ofReal ((2*R)^2) * iidSource μ d B := by
  let G := indexDAG S
  let P := fun x : Source d => Supported A x ∧ x ∉ B
  let Y (x : Source d) : Values d (fun _ => w) G :=
    Fin.cases (motive := fun v => Block (outputDim G d (fun _ => w) v)) (f x) (fun i => x i)
  have hh (x : Source d) (v : DemandGate G) :
      Y x v = wanted G (demandGroup_spec G v) x := by
    obtain ⟨v,hv⟩ := v
    cases v using Fin.cases with
    | zero => simp [G,indexDAG] at hv
    | succ i => rfl
  have hy (x : Source d) (hx : P x) (v : DemandGate G) (k) : |Y x v k| ≤ R := by
    rw [hh]
    exact hr _ (hx.1 _ _)
  have hL (v : Fin (s+1)) (x y : Source d) (hx : P x) (hy : P y) :
      dist (Y x v) (Y y v) ≤ (C:ℝ) * dist (ports G v x (Y x)) (ports G v y (Y y)) := by
    rw [Prod.dist_eq]
    cases v using Fin.cases with
    | zero =>
      apply (hf.enc _ _ hx hy).trans
      apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
      apply (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).mpr
      intro j
      exact le_max_of_le_left (dist_le_pi_dist _ _ (⟨j,by simp [G,indexDAG]⟩ : G.raw 0))
    | succ i =>
      refine hf.dec x y hx hy i _ ?_ ?_
      · exact le_max_of_le_right (dist_le_pi_dist _ _ (⟨0,by simp [G,indexDAG]⟩ : G.incoming i.succ))
      · intro j hj
        exact le_max_of_le_left (dist_le_pi_dist _ _ (⟨j,by simpa [G,indexDAG] using hj⟩ :
          G.raw i.succ))
  obtain ⟨g,hg,he,hclip⟩ := realize_bounded_on G P Y C hR hy hL
  let D := (Fintype.card (DemandGate G) : ℝ≥0∞) * ENNReal.ofReal ((2*R)^2)
  refine ⟨g,hg,?_⟩
  calc
    _ ≤ ∫⁻ x, B.indicator (fun _ => D) x ∂iidSource μ d := by
      apply lintegral_mono_ae
      filter_upwards [ae_supported_iid (d := d) hA hμ] with x hx
      by_cases h : x ∈ B
      · rw [Set.indicator_of_mem h]
        apply normalizedSquareError_bound g x (D := 2*R)
        intro v k
        rw [Real.dist_eq,two_mul]
        exact (abs_sub _ _).trans (add_le_add (hclip x v k) (hr _ (hx _ _)))
      · have hz : ∀ v : DemandGate (indexDAG S), run (indexDAG S) g x v =
            wanted (indexDAG S) (demandGroup_spec (indexDAG S) v) x := fun v =>
          (congrFun (he x ⟨hx,h⟩) v).trans (hh x v)
        simp [normalizedSquareError,hz]
    _ = _ := by rw [lintegral_indicator hB,setLIntegral_const,mul_comm]

#print axioms Network.Source.exact_index_bound
#print axioms Network.Source.bounded_index_code
end Network.Source
