import Network.LanguagePartition
import Network.LanguageUniform

namespace Network.Language
open Set MeasureTheory
noncomputable section
open scoped Classical

variable {s n m : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}

/-- Fixed-dimensional real closed field elimination. Finitely many input
families share a degree bound and a polynomial bound on predicate count.
The parameter N counts instances, not coefficients or sample points. -/
def Elimination (D : FormatDefinability) (G : Topology s n) (L : SourceLayout G)
    (d : Fin s → ℕ) (b : Fin n → ℕ) : Prop :=
  ∀ (r : Fin s → ℕ) (φ : (i : Fin s) → Block (r i) → Set (Space G L d b i)),
    (∀ i, Joint D (φ i)) →
    ∃ (M q : ℝ) (e : ℕ), 0 < M ∧ 0 ≤ q ∧ 0 < e ∧
      ∀ i (E : Set (Space G L d b i)) (N : ℝ), 1 ≤ N → Menu (φ i) E N →
        D.Rel E ∧ ∃ F : Finset (MvPolynomial (Fin (d i)) ℝ),
          FormatSignConditions F (Prod.fst '' E) ∧ (F.card:ℝ) ≤ M*N^q ∧
          ∀ a ∈ F, a.totalDegree ≤ e

lemma degree_cost {η K p M q : ℝ} {e : ℕ} (hη : 0 < η) (hK : 1 ≤ K)
    {k : ℕ} (F : Finset (MvPolynomial (Fin k) ℝ)) (hf : (F.card:ℝ) ≤ M*(K*η^(-p))^q)
    (hdeg : ∀ a ∈ F, a.totalDegree ≤ e) :
    (∑ a ∈ F.erase 0, (a.totalDegree:ℝ)) ≤ M*(K^q)*e*η^(-(p*q)) := by
  have hK' : 0 ≤ K := by linarith
  calc
    _ ≤ ∑ _ ∈ F.erase 0, (e:ℝ) := Finset.sum_le_sum fun a ha => by
      exact_mod_cast hdeg a (Finset.mem_of_mem_erase ha)
    _ = ((F.erase 0).card:ℝ)*e := by simp
    _ ≤ M*(K*η^(-p))^q*e := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (by exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 F)) hf
    _ = _ := by
      rw [Real.mul_rpow hK' (Real.rpow_nonneg hη.le _),← Real.rpow_mul hη.le,neg_mul]
      ring

theorem polynomial_grid (C : Cells D G L d b)
    (reg : Regularity D (Space G L d b)) (qe : Elimination D G L d b)
    (f : Block m → Analog G d b) (hf : Fixed G L D f) (hn : Infeasible G d b) :
    ∃ H γ : ℝ, 0 < H ∧ 0 < γ ∧ ∀ (A : Finset ℝ), A.Nonempty → ∀ θ : Block m,
      ∀ enc : ∀ i, Block (d i) → WireBlock G L d b i,
        (Measure.pi (formatGridLaw G L A enc)).real (formatRelation G L (f θ)) ≤
          H * (A.card : ℝ)^(-γ) := by
  obtain ⟨K,p,hK,hp,r,φ,hφ,part⟩ := reg _ (fun θ => formatRelation G L (f θ))
    (joint_relation G L D f hf)
  obtain ⟨M,q,e,hM,hq,he,Q⟩ := qe r φ hφ
  have pos : 0 < K := by linarith
  have exp : 0 < p+1+p*q := by positivity
  let γ := (p+1+p*q)⁻¹
  let H := (M*K^q*e/(1/(2*K)))^γ
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H,γ,hH,inv_pos.mpr exp,?_⟩
  intro A hA θ enc
  let η := (Measure.pi (formatGridLaw G L A enc)).real (formatRelation G L (f θ))
  by_cases hη : 0 < η
  · let X := formatGraphGrid G L A enc
    have hx := finite_graph G L hA enc
    have : ∀ i, IsProbabilityMeasure (formatGridLaw G L A enc i) :=
      fun i => ⟨by
        change Measure.uniformOfFinset (X i) univ = 1
        rw [Measure.uniformOfFinset_apply]
        simp
        exact ENNReal.div_self (Nat.cast_ne_zero.mpr (hx i).card_ne_zero) (by finiteness)⟩
    have h₁ : η ≤ 1 := measureReal_le_one
    obtain ⟨k,E,Z,hk,hm,hs,hz,cover⟩ := part θ X hx η hη h₁
    obtain ⟨j,hj⟩ := large_piece (formatGridLaw G L A enc) hη hK _ le_rfl E Z hk
      (fun j i => (hm j i).1) hz cover
    have hn' : 1 ≤ K * η^(-p) := by
      rw [Real.rpow_neg hη.le]
      exact one_le_mul_of_one_le_of_one_le hK (one_le_inv₀ (Real.rpow_pos_of_pos hη _)
        |>.mpr (Real.rpow_le_one hη.le h₁ hp))
    have Hq i := Q i (E j i) _ hn' (hm j i).2
    choose F hF hsize hdeg using fun i => (Hq i).2
    exact format_semialgebraic_grid_success G L (f θ) C.cell (C.geometry f hf θ) hn hA enc
      (c:=1/(2*K)) (C:=M*K^q*e) (p:=p+1) (q:=p*q) (by positivity) exp hη
      (E j) (hs j) hj (fun i => C.choice i (Hq i).1 f hf θ) F hF
      (fun i => degree_cost hη hK (F i) (hsize i) (hdeg i))
  · exact le_trans (not_lt.mp hη) (by positivity)

end
#print axioms polynomial_grid
end Network.Language
