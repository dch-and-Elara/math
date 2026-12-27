import Network.SourceNormFactor

namespace Network.Source.NormDiagram
open Set Filter MeasureTheory
open scoped _root_.Topology

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E F : Fin n → Type*} [∀ v, NormedAddCommGroup (E v)] [∀ v, NormedSpace ℝ (E v)]
  [∀ v, NormedAddCommGroup (F v)] [∀ v, NormedSpace ℝ (F v)]

/-- The source map into a port must use only its authorized projections.
    The second argument consists exactly of the incoming wire values. The port
    space itself may use a norm different from the product norm. -/
def Ports (I : Fin n → Finset (Fin n)) :=
  ∀ v, (X × (∀ w : I v, F w)) →L[ℝ] E v

variable {I : Fin n → Finset (Fin n)} (P : Ports (X := X) (E := E) (F := F) I)

def run (earlier : ∀ v, ∀ w : I v, w.val.val < v.val) (f : ∀ v, E v → F v)
    (x : X) (v : Fin n) : F v :=
  f v (P v (x,fun w : I v => run earlier f x w.val))
termination_by v.val
decreasing_by exact earlier v w

theorem run_eq (earlier : ∀ v, ∀ w : I v, w.val.val < v.val) (f : ∀ v, E v → F v)
    (x : X) (v : Fin n) : run P earlier f x v = f v (P v (x,fun w : I v => run P earlier f x w)) :=
  run.eq_def P earlier f x v

theorem run_lipschitz (earlier : ∀ v, ∀ w : I v, w.val.val < v.val) (f : ∀ v, E v → F v)
    {L : Fin n → NNReal} (hL : ∀ v, LipschitzWith (L v) (f v)) (v : Fin n) :
    ∃ K : NNReal, LipschitzWith K (fun x => run P earlier f x v) := by
  have hi (w : I v) := run_lipschitz earlier f hL w.val
  choose K hK using hi
  let C : NNReal := 1 + ∑ w, K w
  have hC : 1 ≤ C := by simp [C]
  have hw (w : I v) : K w ≤ C :=
    (Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ w)).trans (by simp [C])
  have hp : LipschitzWith C (fun x : X => (x,fun w : I v => run P earlier f x w.val)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨le_mul_of_one_le_left dist_nonneg (by exact_mod_cast hC),?_⟩
    apply (dist_pi_le_iff (mul_nonneg C.coe_nonneg dist_nonneg)).mpr
    exact fun w => ((hK w).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hw w) dist_nonneg)
  have h := (hL v).comp ((P v).lipschitzWith.comp hp)
  exact ⟨_, by simpa only [Function.comp_def,← run_eq P earlier f] using h⟩
termination_by v.val
decreasing_by exact earlier v w

theorem linearize_open [FiniteDimensional ℝ X] [∀ v, FiniteDimensional ℝ (F v)]
    (ext : ∀ v, LinearExtension (E v) (F v))
    (earlier : ∀ v, ∀ w : I v, w.val.val < v.val) (f : ∀ v, E v → F v)
    {L : Fin n → NNReal} (hL : ∀ v, LipschitzWith (L v) (f v))
    (demand : Finset (Fin n)) (want : ∀ v, X →L[ℝ] F v)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (hex : ∀ x ∈ U, ∀ v ∈ demand, run P earlier f x v = want v x) :
    ∃ g : ∀ v, E v →L[ℝ] F v, (∀ v, ‖g v‖ ≤ (L v : ℝ)) ∧
      ∀ x v, v ∈ demand → run P earlier (fun w => g w) x v = want v x := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ := (Module.Basis.ofVectorSpace ℝ X).addHaar
  have hae (v : Fin n) : ∀ᵐ x : X ∂μ, DifferentiableAt ℝ (fun y => run P earlier f y v) x :=
    (run_lipschitz P earlier f hL v).choose_spec.ae_differentiableAt
  have hdense : Dense {x : X | ∀ v, DifferentiableAt ℝ (fun y => run P earlier f y v) x} :=
    μ.dense_of_ae (ae_all_iff.2 hae)
  obtain ⟨x,hx,hD⟩ := hdense.inter_open_nonempty U hU hne
  let D (v : Fin n) := fderiv ℝ (fun y => run P earlier f y v) x
  have hDeriv (v) : HasFDerivAt (fun y => run P earlier f y v) (D v) x := (hD v).hasFDerivAt
  let J (v : Fin n) := (P v).comp ((ContinuousLinearMap.id ℝ X).prod
    (ContinuousLinearMap.pi fun w : I v => D w))
  have hJ (v) : HasFDerivAt (fun y => P v (y,fun w : I v => run P earlier f y w)) (J v) x := by
    apply (P v).hasFDerivAt.comp x
    exact (hasFDerivAt_id x).prodMk (hasFDerivAt_pi.mpr fun w => hDeriv w)
  have hfact (v) := norm_derivative_factor (ext v) (hL v) (hJ v) (hDeriv v)
    (fun y => run_eq P earlier f y v)
  choose g hg hf using hfact
  have hrun (y : X) (v : Fin n) : run P earlier (fun w => g w) y v = D v y := by
    induction v using (measure (fun w : Fin n => w.val)).wf.induction with
    | h v ih =>
      rw [run_eq]
      have he : (fun w : I v => run P earlier (fun j => g j) y w) = fun w : I v => D w y :=
        funext fun w => ih w (earlier v w)
      rw [he]
      exact hf v y
  refine ⟨g,hg,fun y v hv => (hrun y v).trans ?_⟩
  have he : (fun z => run P earlier f z v) =ᶠ[𝓝 x] want v :=
    Filter.mem_of_superset (hU.mem_nhds hx) (fun z hz => hex z hz v hv)
  rw [(hDeriv v).unique ((want v).hasFDerivAt.congr_of_eventuallyEq he)]

#print axioms Network.Source.NormDiagram.linearize_open
end Network.Source.NormDiagram
