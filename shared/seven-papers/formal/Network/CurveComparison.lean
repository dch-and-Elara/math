import Network.CurveRegions
import Mathlib.LinearAlgebra.Countable

namespace Network
open Set
noncomputable section

/-- Positive rationally independent rates exist in every finite dimension. -/
theorem curve_positive_independent (m : ℕ) :
    ∃ a : Fin m → ℝ, LinearIndependent ℚ a ∧ ∀ i, 0 < a i := by
  induction m with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a,hli,hpos⟩ := ih
    let V := Submodule.span ℚ (range a)
    have hcount : Countable (Submodule.span ℚ (range a)) := inferInstance
    have hc : (V : Set ℝ).Countable := Set.countable_coe_iff.mp hcount
    have hproper : (V : Set ℝ) ≠ univ := by
      intro h
      have hR : Countable ℝ := Set.countable_univ_iff.mp (h ▸ hc)
      exact (uncountable_iff_not_countable ℝ).mp inferInstance hR
    obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem _).mp hproper
    have hxV : x ∉ V := hx
    have hnx : x ≠ 0 := fun e => hxV (e.symm ▸ V.zero_mem)
    have hV : |x| ∉ V := by
      by_cases hx0 : 0 ≤ x
      · rw [abs_of_nonneg hx0]
        exact hxV
      · simpa only [abs_of_neg (lt_of_not_ge hx0), V.neg_mem_iff] using hxV
    exact ⟨Fin.cons |x| a,hli.finCons hV,fun i => Fin.cases (abs_pos.mpr hnx) hpos i⟩

theorem curve_single_link_linear : curveLinearInf (fun _ : Fin 1 => ∅) = 1 := by
  let S : SideInfo 1 := fun _ => ∅
  let g : GraphLinearIndexCode S 1 1 := ⟨LinearMap.proj 0,fun _ => LinearMap.fst ℝ _ _⟩
  have hg : GraphLinearExact g := fun x i => congrArg x (Subsingleton.elim (0 : Fin 1) i)
  have he : 1 ∈ curveLinearRates S := ⟨1,1,by decide,g,hg,by norm_num⟩
  apply le_antisymm
  · apply csInf_le _ he
    refine ⟨0,?_⟩
    rintro _ ⟨d,b,hd,_,_,rfl⟩
    positivity
  · refine le_csInf ⟨1,he⟩ ?_
    rintro _ ⟨d,b,hd,f,hf,rfl⟩
    have inj : Function.Injective f.send := by
      intro x y eq
      funext i
      have hside : (fun j : S i => x j.val) = (fun j : S i => y j.val) := by
        funext j
        exact (Finset.notMem_empty j.val j.property).elim
      exact (hf x i).symm.trans ((congrArg (f.receive i) (Prod.ext eq hside)).trans (hf y i))
    have hab : d ≤ b := by
      simpa [Module.finrank_pi,Module.finrank_pi_fintype] using
        LinearMap.finrank_le_finrank_of_injective (f := f.send) inj
    exact (one_le_div (by exact_mod_cast hd)).mpr (by exact_mod_cast hab)

/-- Both exact criteria on the same one-link law have the indicated closed budgets. -/
theorem curve_single_link_comparison (P : CurveSemialgebraic) (A : CurveRestrictedAnalytic)
    (mode : CurveCriterion) {m : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a) :
    CurveRateRegion (fun _ : Fin 1 => ∅) mode a P.geom = Ici ((m:ℝ)+1) ∧
    CurveRateRegion (fun _ : Fin 1 => ∅) mode a A.geom = Ici 1 := by
  rw [curve_semialgebraic_region _ P mode a ha,curve_restricted_analytic_region _ A mode a,
    curve_single_link_linear,mul_one,Nat.cast_add,Nat.cast_one]
  exact ⟨rfl,rfl⟩

theorem curve_arbitrary_gap (P : CurveSemialgebraic) (A : CurveRestrictedAnalytic)
    (mode : CurveCriterion) (m : ℕ) :
    ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧ CurveInformationDimension (curveLaw a) 1 ∧
      CurveRateRegion (fun _ : Fin 1 => ∅) mode a P.geom = Ici ((m:ℝ)+1) ∧
      CurveRateRegion (fun _ : Fin 1 => ∅) mode a A.geom = Ici 1 := by
  obtain ⟨a,ha,hp⟩ := curve_positive_independent m
  exact ⟨a,hp,curve_information_dimension a,curve_single_link_comparison P A mode a ha⟩

end
#print axioms curve_single_link_comparison
#print axioms curve_arbitrary_gap
end Network
