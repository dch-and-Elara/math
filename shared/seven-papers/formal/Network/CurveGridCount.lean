import Network.CurveGridLaw

namespace Network

open Set Finset MeasureTheory MvPolynomial
open scoped _root_.Topology ENNReal Classical
noncomputable section

/-- The root estimate after flattening the raw curve blocks. Keeping the
factor `N` on the left allows the same statement for the empty block. -/
theorem curve_grid_polynomial_count {m k N D : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (grid : CurveParameterGrid k N) (hg : ∀ j, Function.Injective (grid j))
    (p : MvPolynomial (Fin (k*(m+1))) ℝ) (hp : p ≠ 0) (hD : p.totalDegree ≤ D) :
    ((Finset.univ : Finset (Fin k → Fin N)).filter
      (fun y => eval (curveGridBlock a grid hg y) p = 0)).card * N ≤
      k * (D+1)^(m+1) * N^k := by
  let extGrid (i : ℕ) (j : Fin N) : ℝ := if h : i < k then grid ⟨i,h⟩ j else j.val
  have extInj (i : ℕ) : Function.Injective (extGrid i) := by
    by_cases h : i < k
    · simpa [extGrid,h] using hg ⟨i,h⟩
    · intro j l he
      apply Fin.ext
      exact_mod_cast (show (j.val:ℝ) = l.val from by simpa [extGrid,h] using he)
  let total : ℝ := ∑ i, ∑ j, |grid i j|
  let bound : ℝ := total + N
  have totalNonneg : 0 ≤ total := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have extBound (i : ℕ) (j : Fin N) : extGrid i j ∈ Icc (-bound) bound := by
    apply abs_le.mp
    by_cases h : i < k
    · have hrow : |grid ⟨i,h⟩ j| ≤ ∑ l, |grid ⟨i,h⟩ l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (grid ⟨i,h⟩ l)) (mem_univ j)
      have htotal : (∑ l, |grid ⟨i,h⟩ l|) ≤ total :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg (grid i l))
          (mem_univ (⟨i,h⟩ : Fin k))
      simpa [extGrid,h] using hrow.trans (htotal.trans
        (show total ≤ bound from le_add_of_nonneg_right (Nat.cast_nonneg _)))
    · have hj : (j.val:ℝ) ≤ N := by exact_mod_cast j.isLt.le
      simpa [extGrid,h] using hj.trans (show (N:ℝ) ≤ bound from le_add_of_nonneg_left totalNonneg)
  let e : Fin k × Fin (m+1) ≃ Fin (k*(m+1)) := finProdFinEquiv
  let q := renameEquiv ℝ e.symm p
  have hq : q ≠ 0 := fun h => hp ((renameEquiv ℝ e.symm).injective (h.trans (map_zero _).symm))
  have hqD : q.totalDegree ≤ D := (totalDegree_renameEquiv e.symm p).le.trans hD
  have he (y : Fin k → Fin N) :
      eval (fun ij : Fin k × Fin (m+1) => formatCurve a (extGrid ij.1 (y ij.1)) ij.2) q =
        eval (curveGridBlock a grid hg y) p := by
    rw [show q = rename e.symm p from rfl, eval_rename]
    apply congrArg (fun z => eval z p)
    funext j
    let ij := e.symm j
    change formatCurve a (extGrid ij.1 (y ij.1)) ij.2 = formatCurve a (grid ij.1 (y ij.1)) ij.2
    simp [extGrid,ij.1.isLt]
  simpa only [he] using format_curve_product_grid a ha extGrid extInj extBound k q hq hqD

theorem curve_grid_thin_count {m k N D : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (grid : CurveParameterGrid k N) (hg : ∀ j, Function.Injective (grid j))
    (F : Finset (MvPolynomial (Fin (k*(m+1))) ℝ)) {A : Set (Block (k*(m+1)))}
    (hF : FormatSignConditions F A) (hthin : interior A = ∅)
    (hD : ∀ p ∈ F, p.totalDegree ≤ D) :
    ((Finset.univ : Finset (Fin k → Fin N)).filter
      (fun y => curveGridBlock a grid hg y ∈ A)).card * N ≤
        (F.erase 0).card * (k * (D+1)^(m+1)) * N^k := by
  let Z (p : MvPolynomial (Fin (k*(m+1))) ℝ) :=
    (Finset.univ : Finset (Fin k → Fin N)).filter (fun y => eval (curveGridBlock a grid hg y) p = 0)
  have hsub : (Finset.univ.filter fun y => curveGridBlock a grid hg y ∈ A) ⊆
      (F.erase 0).biUnion Z := by
    intro y hy
    obtain ⟨p,hp,hn,hz⟩ := format_sign_zero_cover hF hthin _ (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨p,mem_erase.mpr ⟨hn,hp⟩,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  calc
    _ ≤ (∑ p ∈ F.erase 0, (Z p).card) * N :=
      Nat.mul_le_mul_right N ((Finset.card_le_card hsub).trans card_biUnion_le)
    _ = ∑ p ∈ F.erase 0, (Z p).card * N := Finset.sum_mul ..
    _ ≤ ∑ _ ∈ F.erase 0, k * (D+1)^(m+1) * N^k := Finset.sum_le_sum fun p hp =>
      curve_grid_polynomial_count a ha grid hg p (mem_erase.mp hp).1 (hD p (mem_erase.mp hp).2)
    _ = _ := by simp [mul_assoc]

theorem curve_grid_thin_mass {s n m N D : ℕ} {G : Topology s n} {L : SourceLayout G}
    {k : Fin s → ℕ} {b : Fin n → ℕ} (hN : 0 < N) (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (grid : ∀ i, CurveParameterGrid (k i) N) (hg : ∀ i j, Function.Injective (grid i j))
    (enc : CurveGridEncoder G L k m b) (i : Fin s)
    (E : Set (FormatGraphSpace (d := curveGridWidth k m) (b := b) G L i))
    (F : Finset (MvPolynomial (Fin (curveGridWidth k m i)) ℝ))
    (hF : FormatSignConditions F (Prod.fst '' E)) (hthin : interior (Prod.fst '' E) = ∅)
    (hD : ∀ p ∈ F, p.totalDegree ≤ D) :
    (curveGridGraphLaw a grid hg enc i).real E ≤
      ((F.erase 0).card : ℝ) * ((k i * (D+1)^(m+1) : ℕ) : ℝ) / N := by
  let e := curveGridGraph a grid hg enc i
  let labels := (Finset.univ : Finset (Fin (k i) → Fin N))
  have hsub : (labels.filter fun y => e y ∈ E) ⊆
      labels.filter (fun y => curveGridBlock a (grid i) (hg i) y ∈ Prod.fst '' E) := by
    intro y hy
    obtain ⟨hyL,hyE⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyL,⟨e y,hyE,rfl⟩⟩
  have hcount := (Nat.mul_le_mul_right N (Finset.card_le_card hsub)).trans
    (curve_grid_thin_count a ha (grid i) (hg i) F hF hthin hD)
  rw [curveGridGraphLaw, measureReal_def, Measure.uniformOfFinset_apply, curveGridGraphSupport_card,
    curveGridGraphSupport, Finset.filter_map, Finset.card_map, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (le_div_iff₀ hN').mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hN' _)).mpr
  exact_mod_cast hcount

end
#print axioms curve_grid_thin_mass
end Network
