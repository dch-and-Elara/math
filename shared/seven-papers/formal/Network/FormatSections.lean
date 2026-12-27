import Network.AffineTrace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Network

open Set Filter ContinuousLinearMap
open scoped _root_.Topology

section Fiber

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local fiber parametrizations supply exactly the kernel directions of the
    derivative. This is the local consequence of the constant rank theorem
    used in the tame argument. -/
def FormatFiberTangents (A : X → E) (J : X →L[ℝ] E) (x : X) : Prop :=
  ∀ u, J u = 0 → ∃ c : ℝ → X, c 0 = x ∧ HasDerivAt c u 0 ∧
    ∀ᶠ t in 𝓝 0, A (c t) = A x

theorem format_derivative_fiber {A : X → E} {B : X → F} {J : X →L[ℝ] E}
    {D : X →L[ℝ] F} {x : X} (hB : HasFDerivAt B D x)
    (hf : FormatFiberTangents A J x)
    (he : ∀ y, A y = A x → B y = B x) :
    ∀ u, J u = 0 → D u = 0 := by
  intro u hu
  obtain ⟨c, hc, hcd, hca⟩ := hf u hu
  have hd : HasDerivAt (B ∘ c) (D u) 0 := hB.comp_hasDerivAt_of_eq 0 hcd hc.symm
  have heq : B ∘ c =ᶠ[𝓝 0] fun _ => B x := hca.mono fun t ht => he (c t) ht
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (B x)).congr_of_eventuallyEq heq)

theorem format_factor_kernel [FiniteDimensional ℝ E]
    (J : X →L[ℝ] E) (D : X →L[ℝ] F) (h : ∀ u, J u = 0 → D u = 0) :
    ∃ T : E →L[ℝ] F, ∀ u, T (J u) = D u := by
  let j := J.toLinearMap
  let r := j.rangeRestrict
  obtain ⟨lift, hlift⟩ := r.exists_rightInverse_of_surjective j.range_rangeRestrict
  obtain ⟨p, hp⟩ := j.range.subtype.exists_leftInverse_of_injective j.range.ker_subtype
  refine ⟨(D.toLinearMap.comp (lift.comp p)).toContinuousLinearMap, fun u => ?_⟩
  have hp' : p (J u) = r u := DFunLike.congr_fun hp (r u)
  have hl' : J (lift (r u)) = J u := congrArg Subtype.val (DFunLike.congr_fun hlift (r u))
  have hz : J (lift (r u) - u) = 0 := by rw [map_sub, hl', sub_self]
  have hd := h _ hz
  rw [map_sub, sub_eq_zero] at hd
  change D (lift (p (J u))) = D u
  rw [hp', hd]

end Fiber

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Derivative of the *actual* allowed port tuple, including each authorized raw side. -/
noncomputable def formatPortDerivative
    (D : (v : Fin n) → Source d →L[ℝ] Block (outputDim G d b v)) (v : Fin n) :
    Source d →L[ℝ] Inputs G (fun i => Block (d i))
      (fun w => Block (outputDim G d b w)) v :=
  (ContinuousLinearMap.pi fun i : G.raw v => ContinuousLinearMap.proj i.val).prod
    (ContinuousLinearMap.pi fun w : G.incoming v => D w)

/-- Linearize a genuine execution once the realized port maps have the local
    fiber charts supplied by constant rank. The local downstream functions
    may be discontinuous on their ambient spaces. -/
theorem format_linearize_fibers (f : Analog G d b) {x : Source d}
    (D : (v : Fin n) → Source d →L[ℝ] Block (outputDim G d b v))
    (hD : ∀ v, HasFDerivAt (fun y => run G f y v) (D v) x)
    (hF : ∀ v, FormatFiberTangents (fun y => ports G v y (run G f y))
      (formatPortDerivative G D v) x)
    (hExact : ∀ᶠ y in 𝓝 x, ∀ v i (h : G.demand v = some i),
      run G f y v = wanted G h y) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  have hfactor (v : Fin n) :=
    format_factor_kernel (formatPortDerivative G D v) (D v)
      (format_derivative_fiber (hD v) (hF v) fun y hy => by
        rw [run_ports G f y, run_ports G f x, hy])
  choose g hg using hfactor
  refine ⟨g, fun u _ v i hv => ?_⟩
  have hrun : run G (fun v => g v) u v = D v u := by
    apply run_unique G _ u (fun w => D w u)
    exact fun w => (hg w u).symm
  rw [hrun]
  have hlocal : (fun y => run G f y v) =ᶠ[𝓝 x] wantedLinear G (d := d) (b := b) hv :=
    hExact.mono fun y hy => hy v i hv
  have hd' := (wantedLinear G (d := d) (b := b) hv).hasFDerivAt.congr_of_eventuallyEq hlocal
  rw [(hD v).unique hd']
  rfl

/-- Independent source replacement in the actual topology. -/
noncomputable def formatSeparate (R : SourceLayout G) (f : Analog G d b)
    (enc : ∀ i, Block (d i) → WireBlock G R d b i) : Analog G d b :=
  fun v p => if h : R.origin v = none then f v p else
    let o := Option.ne_none_iff_exists'.mp h
    let i := o.choose
    enc i (p.1 ⟨i, R.raw_access v i o.choose_spec⟩) ⟨v, o.choose_spec⟩

/-- Actual downstream exact feasibility with graph variables specifying
    original raw sources and their separately owned output wires. -/
def formatRelation (R : SourceLayout G) (f : Analog G d b) :
    Set ((i : Fin s) → Block (d i) × WireBlock G R d b i) :=
  {z | ∀ v i (h : G.demand v = some i),
    run G (fun w p => if hw : R.origin w = none then f w p else
      let o := Option.ne_none_iff_exists'.mp hw
      (z o.choose).2 ⟨w, o.choose_spec⟩) (fun i => (z i).1) v =
        wanted G h (fun i => (z i).1)}

theorem format_relation_iff (R : SourceLayout G) (f : Analog G d b)
    (enc : ∀ i, Block (d i) → WireBlock G R d b i) (x : Source d) :
    (fun i => (x i, enc i (x i))) ∈ formatRelation G R f ↔
      ∀ v i (h : G.demand v = some i), run G (formatSeparate G R f enc) x v =
        wanted G h x := by
  let fixed : Analog G d b := fun w p => if hw : R.origin w = none then f w p else
    let o := Option.ne_none_iff_exists'.mp hw
    enc o.choose (x o.choose) ⟨w, o.choose_spec⟩
  have hr (v : Fin n) : run G fixed x v = run G (formatSeparate G R f enc) x v := by
    apply run_unique G _ x (run G (formatSeparate G R f enc) x) _ v
    intro w
    rw [run_ports G (formatSeparate G R f enc) x w]
    rfl
  change (∀ v i (h : G.demand v = some i), run G fixed x v = wanted G h x) ↔ _
  simp only [hr]

/-- Product sections give exactness throughout a genuine open raw product.
    Each encoder reads only the raw block belonging to its source. -/
theorem format_sections_exact (R : SourceLayout G) (f : Analog G d b)
    (C : (i : Fin s) → Set (Block (d i) × WireBlock G R d b i))
    (hC : univ.pi C ⊆ formatRelation G R f)
    (U : (i : Fin s) → Set (Block (d i)))
    (enc : ∀ i, Block (d i) → WireBlock G R d b i)
    (hsect : ∀ i x, x ∈ U i → (x, enc i x) ∈ C i) :
    ∀ x ∈ univ.pi U, ∀ v i (h : G.demand v = some i),
      run G (formatSeparate G R f enc) x v = wanted G h x := by
  intro x hx
  apply (format_relation_iff G R f enc x).mp
  exact hC fun i hi => hsect i (x i) (hx i hi)

#print axioms Network.format_linearize_fibers
#print axioms Network.format_relation_iff
#print axioms Network.format_sections_exact

end Network
