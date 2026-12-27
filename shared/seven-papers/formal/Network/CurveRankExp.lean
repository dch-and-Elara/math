import Network.CurveRankStatistics
import Network.LanguageSyntax

namespace Network

open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section

/-- The extra symbol of the real exponential field, as a graph relation. -/
inductive CurveRankExpSymbols : (n : ℕ) → Set (Block n) → Prop
  | expGraph : CurveRankExpSymbols 2 {z | Real.exp (z 0) = z 1}

private theorem rank_exp_map {D : FormatDefinability} (M : Language.Interprets CurveRankExpSymbols D) :
    D.Map Real.exp := by
  let u (z : ℝ × ℝ) : Block 2 := Fin.cases z.1 (fun _ => z.2)
  have hu : D.Map u := D.tuple fun i => Fin.cases D.fst (fun _ => D.snd) i
  have hR : D.Rel {z : Block 2 | Real.exp (z 0) = z 1} := M.symbol CurveRankExpSymbols.expGraph
  exact M.graph (f := Real.exp) (M.pull (f := u) hu hR)

private theorem rank_exp_interval {D : FormatDefinability} (M : Language.Interprets CurveRankExpSymbols D) :
    D.Rel (Icc (0 : ℝ) 1) := by
  have h₀ : D.Rel {t : ℝ | t < 0} := M.pull (D.pair M.scalar (M.const 0)) M.lt
  have h₁ : D.Rel {t : ℝ | 1 < t} := M.pull (D.pair (M.const 1) M.scalar) M.lt
  have he : Icc (0 : ℝ) 1 = {t : ℝ | t < 0}ᶜ ∩ {t : ℝ | 1 < t}ᶜ := by
    ext t
    simp only [mem_Icc, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt]
  rw [he]
  exact M.conj (M.neg h₀) (M.neg h₁)

theorem curve_rank_exp_chart {m : ℕ} {D : FormatDefinability}
    (M : Language.Interprets CurveRankExpSymbols D) (a : Fin m → ℝ) : D.Map (formatCurve a) := by
  apply D.tuple
  intro j
  refine Fin.cases M.scalar (fun i => ?_) j
  change D.Map (fun t : ℝ => Real.exp (a i * t))
  have hp : D.Map (fun t : ℝ => (a i,t)) := D.pair (M.const (a i)) M.scalar
  have hmul : D.Map (fun t : ℝ => a i * t) :=
    D.comp (f := fun t : ℝ => (a i,t)) (g := fun z : ℝ × ℝ => z.1*z.2) hp M.mul
  exact D.comp (g := Real.exp) hmul (rank_exp_map M)

private theorem rank_curve_null_singleton {m : ℕ} (a : Fin m → ℝ) :
    NullSingletonClass (curveLaw a) := by
  let _ := curve_unit_null_singleton
  refine ⟨fun z => ?_⟩
  rw [curveLaw, Measure.map_apply (curve_continuous a).measurable (measurableSet_singleton z)]
  apply measure_mono_null (t := {z 0}) _ (measure_singleton _)
  intro t ht
  exact congrFun (show formatCurve a t = z from ht) 0

private theorem rank_curve_carrier_full {m : ℕ} (a : Fin m → ℝ) :
    curveLaw a (formatCurve a '' Icc (0 : ℝ) 1) = 1 := by
  have hc := isCompact_Icc.image (curve_continuous a) (s := Icc (0 : ℝ) 1)
  rw [curveLaw, Measure.map_apply (curve_continuous a).measurable hc.isClosed.measurableSet]
  have hpre : formatCurve a ⁻¹' (formatCurve a '' Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨u,hu,he⟩
      exact (show u = t from congrFun he 0) ▸ hu
    · exact fun ht => mem_image_of_mem _ ht
  rw [hpre]
  exact (prob_compl_eq_zero_iff measurableSet_Icc).mp formatUnitUniform_supported

/-- In any interpreted o-minimal real expansion with the real exponential,
the actual curve law is concentrated at rank one. The two additional
dimension rules concern all zero-dimensional sets and images of subsets of
the line under arbitrary definable maps. -/
theorem curve_rank_exp_statistics {m : ℕ} {D : FormatDefinability}
    {T : FormatLawChartTheory (m+1) D} (M : Language.Interprets CurveRankExpSymbols D)
    (finiteZero : ∀ E, T.Below 0 E → E.Finite)
    (imageLine : ∀ {E : Set ℝ} {g : ℝ → Block (m+1)}, D.Rel E → D.Map g → T.Below 1 (g '' E))
    (a : Fin m → ℝ) (A : FormatLayeredAtlas D T (curveLaw a)) : CurveRankStatistics A 1 := by
  let _ := rank_curve_null_singleton a
  obtain ⟨Z,hZ,hcover⟩ := A.layer_cover 0
  have hzero : curveLaw a (A.layer 0) = 0 := by
    rw [hcover]
    exact measure_iUnion_null fun j => (finiteZero _ (hZ j)).measure_zero _
  let K := formatCurve a '' Icc (0 : ℝ) 1
  have hK : T.Below 1 K := imageLine (rank_exp_interval M) (curve_rank_exp_chart M a)
  have hc : FormatCountableCover (T.Below 1) K := ⟨fun _ => K,fun _ => hK,(iUnion_const _).symm⟩
  have hone : curveLaw a (A.layer 1) = 1 := by
    apply le_antisymm prob_le_one
    rw [← rank_curve_carrier_full a]
    exact A.layer_max 1 K hc
  have hfull : ∀ᵐ x ∂curveLaw a, x ∈ A.layer 1 :=
    mem_ae_iff.mpr ((prob_compl_eq_zero_iff (format_law_layer_measurable A 1)).mpr hone)
  have hout : ∀ᵐ x ∂curveLaw a, x ∉ A.layer 0 := ae_iff.mpr (by simpa using hzero)
  apply curve_rank_statistics_of_ae A
  filter_upwards [A.rank_layer,hfull,hout] with x hx h1 h0
  have hle := (hx 1).mpr h1
  have hn := mt (hx 0).mp h0
  omega

/-- Both exact-rate criteria for the same iid curve law in the exponential
language, on any central side-information graph. -/
theorem curve_rank_exp_region {s m : ℕ} (S : SideInfo s) (L : CurveOminimal)
    {T : FormatLawChartTheory (m+1) L.code} (H : FormatLawRateGeometry L.code T)
    (M : Language.Interprets CurveRankExpSymbols L.code)
    (finiteZero : ∀ E, T.Below 0 E → E.Finite)
    (imageLine : ∀ {E : Set ℝ} {g : ℝ → Block (m+1)}, L.code.Rel E → L.code.Map g → T.Below 1 (g '' E))
    (a : Fin m → ℝ) (mode : CurveCriterion) :
    CurveRateRegion S mode a L = Ici (curveLinearInf S) := by
  obtain ⟨A⟩ := format_maximal_layers_to_atlas L.code T (curveLaw a)
  have h := curve_rank_exp_statistics M finiteZero imageLine a A
  obtain ⟨hb,he⟩ := format_law_closed_rates (S := S) H A
  rw [h.average, Nat.cast_one, one_mul, curve_rank_linearRate_eq] at hb
  rw [h.top, Nat.cast_one, one_mul, curve_rank_linearRate_eq] at he
  rw [curve_rank_region_eq]
  cases mode
  · exact he
  · exact hb

end
#print axioms curve_rank_exp_chart
#print axioms curve_rank_exp_statistics
#print axioms curve_rank_exp_region
end Network
