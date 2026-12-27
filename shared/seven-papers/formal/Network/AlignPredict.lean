import Network.AlignKraft
noncomputable section
namespace Network.Align
open MeasureTheory Real Filter Finset
open scoped ENNReal
variable {I B : Type} [Fintype I] [Fintype B]

/-- Countable change of measure. The index witnessing the pointwise
    estimate need not be measurably selected. -/
theorem gibbs {a : ℝ} (ha : 0 < a) (F : Word B → Vec I → ℝ)
    (hint : ∀ q, Integrable (fun z => exp (F q z)) (γ I))
    (hm : ∀ q, avg (fun z => exp (F q z)) ≤ 1)
    {g : Vec I → ℝ} (hg : Integrable g (γ I))
    (h : ∀ z, ∃ q, g z ≤ F q z - price a q) : avg g ≤ 0 := by
  classical
  let u (q : Word B) (z : Vec I) := exp (-price a q) * exp (F q z)
  have hi (q) : Integrable (u q) (γ I) := (hint q).const_mul _
  have hn (q z) : 0 ≤ u q z := mul_nonneg (exp_pos _).le (exp_pos _).le
  have hup (q) : ∫⁻ z, ENNReal.ofReal (u q z) ∂γ I ≤ ENNReal.ofReal (exp (-price a q)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi q) (Eventually.of_forall (hn q))]
    apply ENNReal.ofReal_le_ofReal
    unfold u
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (exp_pos _).le (hm q)
  have hp (z) : ENNReal.ofReal (max (g z + 1) 0) ≤ ∑' q, ENNReal.ofReal (u q z) := by
    obtain ⟨q,hq⟩ := h z
    rw [tsum_eq_iSup_sum]
    refine le_iSup_of_le ({q} : Finset (Word B)) ?_
    rw [sum_singleton]
    apply ENNReal.ofReal_le_ofReal
    apply max_le _ (hn q z)
    apply (Real.add_one_le_exp _).trans
    unfold u
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hpos : Integrable (fun z => max (g z + 1) 0) (γ I) :=
    (hg.add (integrable_const 1)).pos_part
  have hle : (∫ z, max (g z + 1) 0 ∂γ I) ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1),
      ofReal_integral_eq_lintegral_ofReal hpos (Eventually.of_forall fun _ => le_max_right _ _)]
    refine (lintegral_mono hp).trans ?_
    rw [lintegral_tsum (fun q => (hi q).aestronglyMeasurable.aemeasurable.ennreal_ofReal),
      tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    refine (sum_le_sum fun q _ => hup q).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (kraft ha s)
  have hu : (∫ z, g z + 1 ∂γ I) ≤ 1 :=
    (integral_mono (hg.add (integrable_const 1)) hpos (fun z => le_max_left _ _)).trans hle
  rw [integral_add hg (integrable_const _), integral_const,probReal_univ,one_smul] at hu
  unfold avg
  linarith

def score (Y u : Vec I) : ℝ := (sq Y - sq (Y - u))/2

/-- Conditional standard Gaussian exponential moment. For fixed complementary
    coordinates the exponent is a linear functional minus half an upper bound
    on its variance. -/
def NormalMGF : Prop := ∀ {I : Type} [Fintype I] (P D : Mat I I),
  Orth P → Bound D 1 → ∀ u : Vec I → Vec I, Continuous u →
    Integrable (fun z => exp (score (D (P z)) (u (z - P z)))) (γ I) ∧
    avg (fun z => exp (score (D (P z)) (u (z - P z)))) ≤ 1

theorem predict (M : NormalMGF) {P D : Mat I I} (hp : Orth P) (hd : Bound D 1)
    {a : ℝ} (ha : 0 < a) (u : Word B → Vec I → Vec I) (hu : ∀ q, Continuous (u q))
    (G : Chaos) {C : Vec I → ℝ} (hc : Integrable C (γ I))
    (h : ∀ z, ∃ q, sq (D (P z) - u q (z - P z)) + 2 * price a q ≤ C z) :
    hs (D.comp P) ≤ avg C := by
  have hI : Integrable (fun z => sq (D (P z))) (γ I) := G.linear (D.comp P)
  let F := fun (q : Word B) z => score (D (P z)) (u q (z-P z))
  have hi := fun q => M P D hp hd (u q) (hu q)
  have hh := gibbs ha F (fun q => (hi q).1) (fun q => (hi q).2)
    (g := fun z => (sq (D (P z)) - C z)/2) ((hI.sub hc).div_const _) (by
      intro z
      obtain ⟨q,hq⟩ := h z
      exact ⟨q,by unfold F score; linarith⟩)
  unfold avg at hh
  rw [integral_div, integral_sub hI hc] at hh
  change (∫ z, sq (D (P z)) ∂γ I) ≤ ∫ z, C z ∂γ I
  linarith

#print axioms predict
end Network.Align