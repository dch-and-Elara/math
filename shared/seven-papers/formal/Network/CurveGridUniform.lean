import Network.CurveGridCount
import Network.LanguageTheorems

namespace Network

open Set Finset MeasureTheory
open scoped _root_.Topology Classical
noncomputable section

variable {s n m r : ℕ} {G : Topology s n} {L : SourceLayout G}
  {k : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}

/-- A uniform bound on the actual independent curve graph laws. The curve
exponents, parameter grids, gate parameters, and source encoders are all
quantified after the constants. -/
theorem curve_grid_polynomial (C : Language.Cells D G L (curveGridWidth k m) b)
    (reg : Language.Regularity D (Language.Space G L (curveGridWidth k m) b))
    (qe : Language.Elimination D G L (curveGridWidth k m) b)
    (f : Block r → Analog G (curveGridWidth k m) b) (hf : Language.Fixed G L D f)
    (hn : Language.Infeasible G (curveGridWidth k m) b) :
    ∃ H γ : ℝ, 0 < H ∧ 0 < γ ∧
      ∀ (a : Fin m → ℝ), LinearIndependent ℚ a → ∀ {N : ℕ}, 0 < N →
      ∀ (grid : ∀ i, CurveParameterGrid (k i) N) (hg : ∀ i j, Function.Injective (grid i j))
        (θ : Block r) (enc : CurveGridEncoder G L k m b),
        (Measure.pi (curveGridGraphLaw a grid hg enc)).real (formatRelation G L (f θ)) ≤
          H * (N : ℝ)^(-γ) := by
  obtain ⟨K,p,hK,hp,rMenu,φ,hφ,part⟩ := reg r (fun θ => formatRelation G L (f θ))
    (Language.joint_relation G L D f hf)
  obtain ⟨M,q,e,hM,hq,_,eliminate⟩ := qe rMenu φ hφ
  let weight : ℝ := ((1 + ∑ i, k i) * (e+1)^(m+1) : ℕ)
  have weightPos : 0 < weight := by dsimp [weight]; positivity
  have expPos : 0 < p+1+p*q := by positivity
  have Kpos : 0 < K := zero_lt_one.trans_le hK
  let cost := M*K^q*weight
  let γ := (p+1+p*q)⁻¹
  let H := (cost/(1/(2*K)))^γ
  have Hpos : 0 < H := by dsimp [H,cost]; positivity
  refine ⟨H,γ,Hpos,inv_pos.mpr expPos,?_⟩
  intro a ha N hN grid hg θ enc
  let μ := curveGridGraphLaw a grid hg enc
  let η := (Measure.pi μ).real (formatRelation G L (f θ))
  change η ≤ H * (N : ℝ)^(-γ)
  by_cases hη : 0 < η
  · let X := curveGridGraphSupport a grid hg enc
    have hX (i : Fin s) : (X i).Nonempty := curveGridGraphSupport_nonempty hN a grid hg enc i
    have (i : Fin s) : IsProbabilityMeasure (μ i) := curveGridGraphLaw_probability hN a grid hg enc i
    have ηle : η ≤ 1 := measureReal_le_one
    obtain ⟨jCount,E,Z,hcount,hm,hsub,hZ,hcover⟩ := part θ X hX η hη ηle
    obtain ⟨j,hMass⟩ := Language.large_piece μ hη hK _ le_rfl E Z hcount
      (fun j i => (hm j i).1) hZ hcover
    have menuNonempty : 1 ≤ K * η^(-p) := by
      rw [Real.rpow_neg hη.le]
      exact one_le_mul_of_one_le_of_one_le hK (one_le_inv₀ (Real.rpow_pos_of_pos hη _)
        |>.mpr (Real.rpow_le_one hη.le ηle hp))
    have proj (i : Fin s) := eliminate i (E j i) _ menuNonempty (hm j i).2
    have thin : ∃ i, interior (Prod.fst '' E j i) = ∅ := by
      by_contra! allFull
      choose g hg' hsection using fun i => C.choice i (proj i).1 f hf θ (allFull i)
      exact hn (format_rectangle_linear G L (f θ) _ (hsub j) g
        (fun i => interior (Prod.fst '' E j i)) (fun _ => isOpen_interior) allFull hsection
        ((C.geometry f hf θ).regular g hg'))
    obtain ⟨i, hi⟩ := thin
    obtain ⟨F,hF,hsize,hdeg⟩ := (proj i).2
    have hweight : ((k i * (e+1)^(m+1) : ℕ) : ℝ) ≤ weight := by
      have hiSum : k i ≤ ∑ i, k i :=
        Finset.single_le_sum (fun w _ => Nat.zero_le (k w)) (Finset.mem_univ i)
      have hiWeight : k i ≤ 1 + ∑ w, k w := hiSum.trans (Nat.le_add_left _ _)
      dsimp only [weight]
      exact_mod_cast Nat.mul_le_mul_right ((e+1)^(m+1)) hiWeight
    have hcost : ((F.erase 0).card : ℝ) * ((k i * (e+1)^(m+1) : ℕ) : ℝ) ≤ cost*η^(-(p*q)) := by
      have hcard : ((F.erase 0).card : ℝ) ≤ F.card := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 F)
      calc
        _ ≤ (M * (K*η^(-p))^q) * weight :=
          mul_le_mul (hcard.trans hsize) hweight (by positivity) (by positivity)
        _ = _ := by
          rw [Real.mul_rpow Kpos.le (Real.rpow_nonneg hη.le _), ← Real.rpow_mul hη.le, neg_mul]
          dsimp [cost]
          ring
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    exact format_power_success_bound hN' hη (by positivity : 0 < 1/(2*K)) expPos
      ((hMass i).trans ((curve_grid_thin_mass hN a ha grid hg enc i (E j i) F hF hi hdeg).trans
        (div_le_div_of_nonneg_right hcost hN'.le)))
  · exact (not_lt.mp hη).trans (by positivity)

/-- Fixed ordered-field formulas give the uniform power law for actual
execution under independent uniform parameter labels. -/
theorem program_curve_grid_polynomial (M : Language.Interprets Language.orderedField D)
    (C : Language.Cells D G L (curveGridWidth k m) b)
    (reg : Language.Regularity D (Language.Space G L (curveGridWidth k m) b))
    (qe : Language.Elimination D G L (curveGridWidth k m) b)
    (f : Block r → Analog G (curveGridWidth k m) b) (hf : Language.Program Language.orderedField L f)
    (hn : Language.Infeasible G (curveGridWidth k m) b) :
    ∃ H γ : ℝ, 0 < H ∧ 0 < γ ∧
      ∀ (a : Fin m → ℝ), LinearIndependent ℚ a → ∀ {N : ℕ}, 0 < N →
      ∀ (grid : ∀ i, CurveParameterGrid (k i) N) (hg : ∀ i j, Function.Injective (grid i j))
        (θ : Block r) (enc : CurveGridEncoder G L k m b),
        (curveGridLabelLaw k N).real {y |
          let x : Source (curveGridWidth k m) := fun i => curveGridBlock a (grid i) (hg i) (y i)
          ∀ v i (h : G.demand v = some i),
            run G (formatSeparate G L (f θ) enc) x v = wanted G h x} ≤ H * (N : ℝ)^(-γ) := by
  have hfixed := Language.fixed M hf
  obtain ⟨H,γ,hH,hγ,h⟩ := curve_grid_polynomial C reg qe f hfixed hn
  refine ⟨H,γ,hH,hγ,fun a ha N hN grid hg θ enc => ?_⟩
  have hR : MeasurableSet (formatRelation G L (f θ)) :=
    C.cell.fibers.productMeasurable (C.geometry f hfixed θ).relation
  rw [← curve_grid_execution_success hN a grid hg enc (f θ) hR]
  exact h a ha hN grid hg θ enc

end
#print axioms curve_grid_polynomial
#print axioms program_curve_grid_polynomial
end Network
