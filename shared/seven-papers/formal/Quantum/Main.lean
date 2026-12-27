import Quantum.Upper
import Quantum.NearTheta
import Quantum.Unitary
import Quantum.Intersection
import Quantum.DSW
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Algebra.Order.Floor.Semiring

namespace Quantum

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d] {ε : ℝ}

noncomputable abbrev NearPower (d : ℕ) [NeZero d] (ε : ℝ) (n : ℕ) :=
  power (κ := Fin n) (graphNear d ε)

/-- A witnessed exact maximum for the generalized model at each tensor power. -/
theorem near_generalized_exact (he : ε ≠ 0) (n : ℕ) :
    (∃ (M : Type) (_ : Fintype M) (_ : GeneralizedCode (NearPower d ε n) M
      (Fin n → Fin d) Unit), Fintype.card M = d ^ n) ∧
    ∀ {M R K : Type} [Fintype M] [Fintype R] [DecidableEq R] [Fintype K],
      GeneralizedCode (NearPower d ε n) M R K → Fintype.card M ≤ d ^ n := by
  refine ⟨⟨Fin n → Fin d, inferInstance, near_generalized_code he, by simp⟩, ?_⟩
  intro M R K _ _ _ _ C
  simpa using near_generalized_upper he C

theorem near_ordinary_one_of_DSW (h7 : DSWLemma7) (hd : 3 ≤ d) (he : 0 < ε)
    (hs : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1))) :
    Nonempty (UnitaryCode (graphNear d ε) Bool) ∧
    ∀ {M R K : Type} [Fintype M] [Fintype R] [DecidableEq R] [Fintype K],
      OrdinaryCode (graphNear d ε) M R K → Fintype.card M ≤ 2 := by
  refine ⟨⟨near_unitary_pair (by omega) he.ne'⟩, ?_⟩
  intro M R K _ _ _ _ C
  have hu := (h7 _ (near_operatorSystem he.ne') C).trans (near_theta_le he hd hs)
  by_contra! h
  have h' : (3 : ℝ) ≤ Fintype.card M := by exact_mod_cast (show 3 ≤ Fintype.card M by omega)
  linarith

theorem near_ordinary_power_of_DSW (h7 : DSWLemma7) (h10 : DSWCorollary10)
    (hd : 3 ≤ d) (he : 0 < ε) (hs : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1)))
    (n : ℕ) {M R K : Type} [Fintype M] [Fintype R] [DecidableEq R] [Fintype K]
    (C : OrdinaryCode (NearPower d ε n) M R K) :
    (Fintype.card M : ℝ) ≤ (5/2 : ℝ) ^ n := by
  have hop := near_operatorSystem (d := d) he.ne'
  apply (h7 _ (operatorSystem_power hop) C).trans
  rw [theta_power_of_DSW h10 _ hop]
  have hnonneg : 0 ≤ theta (graphNear d ε) := by
    by_cases hb : BddAbove (thetaValues (graphNear d ε))
    · obtain ⟨x,hx⟩ := thetaValues_nonempty (graphNear d ε)
      have h : 0 ≤ x := by obtain ⟨m,T,_,_,_,rfl⟩ := hx; exact norm_nonneg _
      exact h.trans (le_csSup hb hx)
    · rw [theta, Real.sSup_of_not_bddAbove hb]
  exact pow_le_pow_left₀ hnonneg (near_theta_le he hd hs) _

/-- The all-power strict comparison, with precisely the two named DSW results as hypotheses. -/
theorem near_strict_separation_of_DSW (h7 : DSWLemma7) (h10 : DSWCorollary10)
    (hd : 3 ≤ d) (he : 0 < ε) (hs : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1)))
    (n : ℕ) (hn : 0 < n)
    {M R K : Type} [Fintype M] [Fintype R] [DecidableEq R] [Fintype K]
    (C : OrdinaryCode (NearPower d ε n) M R K) :
    Fintype.card M < d ^ n := by
  have hd' : (5/2 : ℝ) < d := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h := (near_ordinary_power_of_DSW h7 h10 hd he hs n C).trans_lt
    (pow_lt_pow_left₀ hd' (by norm_num) hn.ne')
  exact_mod_cast h

theorem near_rates_of_DSW (h7 : DSWLemma7) (h10 : DSWCorollary10)
    (hd : 3 ≤ d) (he : 0 < ε) (hs : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1)))
    (n : ℕ) (hn : 0 < n)
    {M R K : Type} [Fintype M] [Nonempty M] [Fintype R] [DecidableEq R] [Fintype K]
    (C : OrdinaryCode (NearPower d ε n) M R K) :
    normalizedBits (Fintype.card M) n ≤ Real.logb 2 (5/2) ∧
    normalizedBits (d ^ n) n = Real.logb 2 d := by
  exact ⟨normalizedBits_mono_bound hn Fintype.card_pos
    (near_ordinary_power_of_DSW h7 h10 hd he hs n C), normalizedBits_pow hn⟩

theorem separation_parameters (b : ℝ) :
    ∃ (d : ℕ) (_ : NeZero d) (ε : ℝ), 3 ≤ d ∧ 0 < ε ∧
      ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1)) ∧
      b < Real.logb 2 d - Real.logb 2 (5/2) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 : ℝ) ^ (b + Real.logb 2 (5/2)))
  let d := k + 3
  let _ : NeZero d := ⟨by omega⟩
  have hd : 3 ≤ d := by omega
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) := by linarith
  let ε := 1 / (4 * (d : ℝ) * ((d : ℝ) - 1))
  have he : 0 < ε := one_div_pos.mpr (mul_pos (by linarith) (by linarith))
  have hs : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1)) := le_rfl
  refine ⟨d,inferInstance,ε,hd,he,hs,?_⟩
  have hlog : b + Real.logb 2 (5/2) < Real.logb 2 d := by
    apply (Real.lt_logb_iff_rpow_lt (by norm_num) hd₀).mpr
    dsimp [d]
    push_cast
    linarith
  linarith

/-- The certified rate gap diverges with dimension while epsilon remains in the paper's range. -/
theorem near_gap_unbounded_of_DSW (h7 : DSWLemma7) (h10 : DSWCorollary10) (b : ℝ) :
    ∃ (d : ℕ) (_ : NeZero d) (ε : ℝ), 3 ≤ d ∧ 0 < ε ∧
      ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1)) ∧
      ∀ (n : ℕ) (_ : 0 < n)
        {M R K : Type} [Fintype M] [Nonempty M] [Fintype R] [DecidableEq R] [Fintype K],
        OrdinaryCode (NearPower d ε n) M R K →
        b < normalizedBits (d ^ n) n - normalizedBits (Fintype.card M) n := by
  obtain ⟨d,_,ε,hd,he,hs,hgap⟩ := separation_parameters b
  refine ⟨d,inferInstance,ε,hd,he,hs,?_⟩
  intro n hn M R K _ _ _ _ _ C
  obtain ⟨h₁,h₂⟩ := near_rates_of_DSW h7 h10 hd he hs n hn C
  linarith

section Numbers

open Filter

variable {I : Type} [Fintype I] [DecidableEq I]

def unassistedSizes (S : Submodule ℂ (Sq I)) : Set ℕ :=
  {N | ∃ (M : Type) (_ : Fintype M), Unassisted S M ∧ Fintype.card M = N}

def generalizedSizes (S : Submodule ℂ (Sq I)) : Set ℕ :=
  {N | ∃ (M R K : Type) (_ : Fintype M) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype K),
    Nonempty (GeneralizedCode S M R K) ∧ Fintype.card M = N}

def ordinarySizes (S : Submodule ℂ (Sq I)) : Set ℕ :=
  {N | ∃ (M R K : Type) (_ : Fintype M) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype K),
    Nonempty (OrdinaryCode S M R K) ∧ Fintype.card M = N}

def unitarySizes (S : Submodule ℂ (Sq I)) : Set ℕ :=
  {N | ∃ (M : Type) (_ : Fintype M), Nonempty (UnitaryCode S M) ∧ Fintype.card M = N}

theorem near_alpha (he : ε ≠ 0) (n : ℕ) : IsGreatest (unassistedSizes (NearPower d ε n)) 1 := by
  have h := near_unassisted_exact (κ := Fin n) (d := d) he
  refine ⟨⟨Unit,inferInstance,h.1,by simp⟩,?_⟩
  rintro _ ⟨M,_,hM,rfl⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr (h.2 M hM)

theorem near_alpha_b (he : ε ≠ 0) (n : ℕ) :
    IsGreatest (generalizedSizes (NearPower d ε n)) (d ^ n) := by
  have h := near_generalized_exact (d := d) he n
  obtain ⟨M,_,C,hM⟩ := h.1
  refine ⟨⟨M,Fin n → Fin d,Unit,inferInstance,inferInstance,inferInstance,inferInstance,⟨C⟩,hM⟩,?_⟩
  rintro _ ⟨M,R,K,_,_,_,_,⟨C'⟩,rfl⟩
  exact h.2 C'

theorem near_alpha_e_one (h7 : DSWLemma7) (hd : 3 ≤ d) (he : 0 < ε)
    (hs : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1))) :
    IsGreatest (ordinarySizes (graphNear d ε)) 2 := by
  obtain ⟨⟨C⟩,h⟩ := near_ordinary_one_of_DSW (d := d) h7 hd he hs
  refine ⟨⟨Bool,Fin d,Unit,inferInstance,inferInstance,inferInstance,inferInstance,⟨C⟩,by simp⟩,?_⟩
  rintro _ ⟨M,R,K,_,_,_,_,⟨C'⟩,rfl⟩
  exact h C'

theorem near_alpha_eU_one (h7 : DSWLemma7) (hd : 3 ≤ d) (he : 0 < ε)
    (hs : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1))) :
    IsGreatest (unitarySizes (graphNear d ε)) 2 := by
  obtain ⟨⟨C⟩,h⟩ := near_ordinary_one_of_DSW (d := d) h7 hd he hs
  refine ⟨⟨Bool,inferInstance,⟨C⟩,by simp⟩,?_⟩
  rintro _ ⟨M,_,⟨C'⟩,rfl⟩
  exact h C'

theorem near_unassisted_capacity (he : ε ≠ 0) :
    Tendsto (fun n => normalizedBits (sSup (unassistedSizes (NearPower d ε n))) n)
      atTop (nhds 0) := by
  have h (n : ℕ) : normalizedBits (sSup (unassistedSizes (NearPower d ε n))) n = 0 := by
    rw [(near_alpha he n).csSup_eq]
    simp [normalizedBits]
  exact tendsto_const_nhds.congr (fun n => (h n).symm)

theorem near_generalized_capacity (he : ε ≠ 0) :
    Tendsto (fun n => normalizedBits (sSup (generalizedSizes (NearPower d ε n))) n)
      atTop (nhds (Real.logb 2 d)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [(near_alpha_b he n).csSup_eq, normalizedBits_pow (by omega)]

private theorem ordinary_one_mem [Nonempty I] (S : Submodule ℂ (Sq I)) :
    1 ∈ ordinarySizes S := by
  let C : OrdinaryCode S Unit I Unit :=
    ⟨maximallyMixed I, (mixed_posDef I).posSemidef, trace_mixed I, fun _ _ => 1,
      fun _ => by simp, fun m l h => (h (Subsingleton.elim m l)).elim⟩
  exact ⟨Unit,I,Unit,inferInstance,inferInstance,inferInstance,inferInstance,⟨C⟩,by simp⟩

theorem near_ordinary_capacity_of_DSW (h7 : DSWLemma7) (h10 : DSWCorollary10)
    (hd : 3 ≤ d) (he : 0 < ε) (hs : ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1))) :
    limsup (fun n => normalizedBits (sSup (ordinarySizes (NearPower d ε n))) n) atTop
      ≤ Real.logb 2 (5/2) := by
  have hb (n : ℕ) (m : ℕ) (hm : m ∈ ordinarySizes (NearPower d ε n)) :
      (m : ℝ) ≤ (5/2 : ℝ) ^ n := by
    obtain ⟨M,R,K,_,_,_,_,⟨C⟩,rfl⟩ := hm
    exact near_ordinary_power_of_DSW h7 h10 hd he hs n C
  have hmax (n : ℕ) :
      ((sSup (ordinarySizes (NearPower d ε n)) : ℕ) : ℝ) ≤ (5/2 : ℝ) ^ n := by
    have hp : (0 : ℝ) ≤ (5/2 : ℝ) ^ n := by positivity
    have hu : sSup (ordinarySizes (NearPower d ε n)) ≤ ⌊(5/2 : ℝ) ^ n⌋₊ :=
      csSup_le ⟨1,ordinary_one_mem _⟩ (fun m hm => (Nat.le_floor_iff hp).mpr (hb n m hm))
    exact (show ((sSup (ordinarySizes (NearPower d ε n)) : ℕ) : ℝ) ≤
      (⌊(5/2 : ℝ) ^ n⌋₊ : ℝ) by exact_mod_cast hu).trans (Nat.floor_le hp)
  have hpositive (n : ℕ) : 0 < sSup (ordinarySizes (NearPower d ε n)) := by
    apply lt_of_lt_of_le Nat.zero_lt_one
    apply le_csSup _ (ordinary_one_mem _)
    exact ⟨⌊(5/2 : ℝ) ^ n⌋₊, fun m hm => (Nat.le_floor_iff (by positivity)).mpr (hb n m hm)⟩
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_eventually_le _ (x := 0)
    exact Eventually.of_forall fun n => div_nonneg (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast hpositive n)) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact normalizedBits_mono_bound (by omega) (hpositive n) (hmax n)

theorem near_capacity_gap_unbounded_of_DSW (h7 : DSWLemma7) (h10 : DSWCorollary10) (b : ℝ) :
    ∃ (d : ℕ) (_ : NeZero d) (ε : ℝ), 3 ≤ d ∧ 0 < ε ∧
      ε ≤ 1 / (4 * (d : ℝ) * ((d : ℝ) - 1)) ∧
      Tendsto (fun n => normalizedBits (sSup (generalizedSizes (NearPower d ε n))) n)
        atTop (nhds (Real.logb 2 d)) ∧
      b < Real.logb 2 d -
        limsup (fun n => normalizedBits (sSup (ordinarySizes (NearPower d ε n))) n) atTop := by
  obtain ⟨d,_,ε,hd,he,hs,hgap⟩ := separation_parameters b
  refine ⟨d,inferInstance,ε,hd,he,hs,near_generalized_capacity he.ne',?_⟩
  linarith [near_ordinary_capacity_of_DSW h7 h10 hd he hs]

end Numbers

end Quantum

#print axioms Quantum.near_unassisted_exact
#print axioms Quantum.near_generalized_exact
#print axioms Quantum.near_theta_le
#print axioms Quantum.near_ordinary_one_of_DSW
#print axioms Quantum.near_ordinary_power_of_DSW
#print axioms Quantum.near_strict_separation_of_DSW
#print axioms Quantum.near_rates_of_DSW
#print axioms Quantum.near_gap_unbounded_of_DSW
#print axioms Quantum.near_alpha
#print axioms Quantum.near_alpha_b
#print axioms Quantum.near_alpha_e_one
#print axioms Quantum.near_alpha_eU_one
#print axioms Quantum.near_unassisted_capacity
#print axioms Quantum.near_generalized_capacity
#print axioms Quantum.near_ordinary_capacity_of_DSW
#print axioms Quantum.near_capacity_gap_unbounded_of_DSW
#print axioms Quantum.intersection_exact
#print axioms Quantum.intersection_in_every_dimension
#print axioms Quantum.intersection_ratio_unbounded
