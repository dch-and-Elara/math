import Network.Model
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace Network

open Filter Set MeasureTheory Module
open scoped _root_.Topology

section Factor

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A distance inequality between two realized maps passes to their derivatives. -/
theorem derivative_bound {A : X → E} {B : X → F} {J : X →L[ℝ] E} {D : X →L[ℝ] F}
    {x : X} {L : ℝ} (hA : HasFDerivAt A J x) (hB : HasFDerivAt B D x)
    (h : ∀ y, dist (B y) (B x) ≤ L * dist (A y) (A x)) (u : X) :
    ‖D u‖ ≤ L * ‖J u‖ := by
  have hu : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hJa := (hA.comp_hasDerivAt_of_eq 0 hu (by simp)).tendsto_slope_zero
  have hDb := (hB.comp_hasDerivAt_of_eq 0 hu (by simp)).tendsto_slope_zero
  apply le_of_tendsto_of_tendsto hDb.norm (hJa.norm.const_mul L)
  apply Eventually.of_forall
  intro t
  simp only [zero_add, Function.comp_apply, zero_smul, add_zero, norm_smul, Real.norm_eq_abs]
  rw [mul_left_comm L]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [dist_eq_norm] using h (x + t • u)

/-- Factor between the actual input and output derivatives, extending each scalar coordinate
    by Hahn–Banach. The output uses the unnormalized sup norm. -/
theorem linear_factor {m : ℕ} (J : X →L[ℝ] E) (D : X →L[ℝ] Block m)
    (L : NNReal) (h : ∀ x, ‖D x‖ ≤ (L : ℝ) * ‖J x‖) :
    ∃ T : E →L[ℝ] Block m, (∀ x, T (J x) = D x) ∧ ‖T‖ ≤ (L : ℝ) := by
  let j := J.toLinearMap
  let r := j.rangeRestrict
  obtain ⟨lift, hlift⟩ := r.exists_rightInverse_of_surjective j.range_rangeRestrict
  have hr (z : j.range) : J (lift z) = z := by
    exact congrArg Subtype.val (DFunLike.congr_fun hlift z)
  have heq (x : X) : D (lift (r x)) = D x := by
    have hz : J (lift (r x) - x) = 0 := by
      rw [map_sub, hr]
      exact sub_self _
    have hzero : ‖D (lift (r x) - x)‖ ≤ 0 := by simpa [hz] using h (lift (r x) - x)
    simpa only [norm_le_zero_iff, map_sub, sub_eq_zero] using hzero
  let f (i : Fin m) : j.range →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj i).toLinearMap.comp (D.toLinearMap.comp lift)).mkContinuous L
      (fun z => (norm_le_pi_norm (D (lift z)) i).trans (by simpa [hr z] using h (lift z)))
  choose g hg hgNorm using fun i => exists_extension_norm_eq j.range (f i)
  refine ⟨ContinuousLinearMap.pi g, fun x => ?_, ?_⟩
  · ext i
    change g i ((r x).val) = D x i
    rw [hg i (r x)]
    exact congrFun (heq x) i
  · apply ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg
    intro z
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg z))).2 (fun i => ?_)
    exact ((g i).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((hgNorm i).trans_le (ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg
        (fun w => (norm_le_pi_norm (D (lift w)) i).trans (by simpa [hr w] using h (lift w)))))
      (norm_nonneg z))

end Factor

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

abbrev Source (d : Fin s → ℕ) := (i : Fin s) → Block (d i)
abbrev Values (d : Fin s → ℕ) (b : Fin n → ℕ) (G : Topology s n) :=
  (v : Fin n) → Block (outputDim G d b v)

theorem ports_dist_le {x x' : Source d} {y y' : Values d b G} {v : Fin n} {R : ℝ}
    (hR : 0 ≤ R) (hx : dist x x' ≤ R)
    (hy : ∀ w : G.incoming v, dist (y w) (y' w) ≤ R) :
    dist (ports G v x y) (ports G v x' y') ≤ R := by
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨(dist_pi_le_iff hR).2 fun i => (dist_le_pi_dist x x' i).trans hx,
    (dist_pi_le_iff hR).2 hy⟩

theorem realized_lipschitz (f : Analog G d b) {L : Fin n → NNReal} (hL : Gains G L f)
    (v : Fin n) : ∃ C : NNReal, LipschitzWith C (fun x => run G f x v) := by
  have hparent (w : G.incoming v) := realized_lipschitz f hL w.val
  choose C hC using hparent
  let M : NNReal := 1 + ∑ w, C w
  have hM : 1 ≤ M := by simp [M]
  have hCM (w : G.incoming v) : C w ≤ M := by
    exact (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ w)).trans
      (by simp [M])
  refine ⟨L v * M, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
  rw [run_ports G f x, run_ports G f x', NNReal.coe_mul, mul_assoc]
  apply ((hL v).dist_le_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ (L v).coe_nonneg
  apply ports_dist_le G (mul_nonneg M.coe_nonneg dist_nonneg)
  · exact le_mul_of_one_le_left dist_nonneg (by exact_mod_cast hM)
  · intro w
    exact ((hC w).dist_le_mul x x').trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCM w) dist_nonneg)
termination_by v.val
decreasing_by exact G.earlier v w w.property

noncomputable def wantedLinear {v : Fin n} {i : Fin s} (h : G.demand v = some i) :
    Source d →L[ℝ] Block (outputDim G d b v) :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (Fin.cast (m := d i) (by simp [outputDim, h]) k) :
      Block (d i) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i : Source d →L[ℝ] Block (d i))

/-- Exact ambient computation on an open source domain gives a linear code of the same
    dimensions and each original local sup gain. -/
theorem linearize_open (f : Analog G d b) {L : Fin n → NNReal} (hL : Gains G L f)
    {U : Set (Source d)} (hU : IsOpen U) (hne : U.Nonempty)
    (hex : ∀ x ∈ U, ∀ v i (h : G.demand v = some i), run G f x v = wanted G h x) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) ∧ ∀ v, ‖g v‖ ≤ (L v : ℝ) := by
  let X := Source d
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ := (Basis.ofVectorSpace ℝ X).addHaar
  have hae (v : Fin n) : ∀ᵐ x : X ∂μ, DifferentiableAt ℝ (fun x => run G f x v) x :=
    (realized_lipschitz G f hL v).choose_spec.ae_differentiableAt
  have hdense : Dense {x : X | ∀ v, DifferentiableAt ℝ (fun x => run G f x v) x} :=
    μ.dense_of_ae (ae_all_iff.2 hae)
  obtain ⟨x, hxU, hxd⟩ := hdense.inter_open_nonempty U hU hne
  let D (v : Fin n) := fderiv ℝ (fun x => run G f x v) x
  have hD (v : Fin n) : HasFDerivAt (fun x => run G f x v) (D v) x := (hxd v).hasFDerivAt
  let raw (v : Fin n) : X →L[ℝ] (∀ i : G.raw v, Block (d i)) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.val
  let J (v : Fin n) :=
    (raw v).prod
      (ContinuousLinearMap.pi fun w : G.incoming v => D w)
  have hJ (v : Fin n) :
      HasFDerivAt (fun y => ports G v y (run G f y)) (J v) x := by
    apply HasFDerivAt.prodMk
    · exact (raw v).hasFDerivAt
    · apply hasFDerivAt_pi.2
      exact fun w => hD w
  have hfactor (v : Fin n) := linear_factor (J v) (D v) (L v)
    (derivative_bound (hJ v) (hD v) fun y => by
      rw [run_ports G f x, run_ports G f y]
      exact (hL v).dist_le_mul _ _)
  choose g hg hnorm using hfactor
  let g' : Analog G d b := fun v => g v
  have hrun (u : X) (v : Fin n) : run G g' u v = D v u := by
    apply run_unique G _ u (fun w => D w u) _ v
    exact fun w => (hg w u).symm
  refine ⟨g, fun u _ v i hv => ?_, hnorm⟩
  change run G g' u v = _
  rw [hrun]
  have hlocal : (fun y => run G f y v) =ᶠ[𝓝 x] wantedLinear G (d := d) (b := b) hv :=
    Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => hex y hy v i hv)
  have hderiv := (wantedLinear G (d := d) (b := b) hv).hasFDerivAt.congr_of_eventuallyEq hlocal
  rw [(hD v).unique hderiv]
  rfl

#print axioms Network.derivative_bound
#print axioms Network.linear_factor
#print axioms Network.linearize_open

end Network
