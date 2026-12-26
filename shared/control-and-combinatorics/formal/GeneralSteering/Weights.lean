import GeneralSteering.Offers
import Gaussian.QuantumBornMeasure

namespace Journal.GeneralSteering

open Journal.Gaussian Matrix Set
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

variable {n N : ℕ} (D : SteeringData n N)

noncomputable def offeredSum (s : Finset (Fin N)) : QuantumMatrix n :=
  ∑ i ∈ s, D.projector i

noncomputable def bobEffect (s : Finset (Fin N)) : Outcome N → QuantumMatrix n
  | none => 1 - offeredSum D s
  | some i => if i ∈ s then D.projector i else 0

@[simp] theorem bobEffect_none (s : Finset (Fin N)) :
    bobEffect D s none = 1 - offeredSum D s := rfl

theorem bobEffect_some (s : Finset (Fin N)) (i : Fin N) :
    bobEffect D s (some i) = if i ∈ s then D.projector i else 0 := rfl

theorem projector_mul_offeredSum {s : Finset (Fin N)} (h : OrthogonalOffers D s)
    {i : Fin N} (hi : i ∈ s) : D.projector i * offeredSum D s = D.projector i := by
  rw [offeredSum, Finset.mul_sum, Finset.sum_eq_single i]
  · exact D.projector_square i
  · exact fun j hj hji => h i hi j hj hji.symm
  · exact fun hn => (hn hi).elim

theorem offeredSum_square {s : Finset (Fin N)} (h : OrthogonalOffers D s) :
    offeredSum D s * offeredSum D s = offeredSum D s := by
  conv_lhs => rw [offeredSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  exact fun i hi => projector_mul_offeredSum D h hi

theorem offeredSum_adjoint (s : Finset (Fin N)) : (offeredSum D s)ᴴ = offeredSum D s := by
  simp [offeredSum, Matrix.conjTranspose_sum, D.projector_adjoint]

theorem bobEffect_positive {s : Finset (Fin N)} (h : OrthogonalOffers D s) (o : Outcome N) :
    (bobEffect D s o).PosSemidef := by
  cases o with
  | none =>
    have hadj : (1 - offeredSum D s)ᴴ = 1 - offeredSum D s := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, offeredSum_adjoint]
    have hsq : (1 - offeredSum D s) * (1 - offeredSum D s) = 1 - offeredSum D s := by
      simp [sub_mul, mul_sub, offeredSum_square D h]
    have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - offeredSum D s)
    rwa [hadj, hsq] at hp
  | some i =>
    rw [bobEffect_some]
    split_ifs
    · have hp := Matrix.posSemidef_conjTranspose_mul_self (D.projector i)
      rwa [D.projector_adjoint, D.projector_square] at hp
    · exact Matrix.PosSemidef.zero

theorem bobEffect_total (s : Finset (Fin N)) : (∑ o : Outcome N, bobEffect D s o) = 1 := by
  rw [Fintype.sum_option, bobEffect_none]
  simp_rw [bobEffect_some]
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (· ∈ s) = s := by ext i; simp
  rw [hs]
  exact sub_add_cancel _ _

noncomputable def aliceState (mode : Outcome N) : Outcome N → QuantumMatrix n
  | none => D.rho - (match mode with | none => 0 | some j => D.substate j)
  | some i => if mode = some i then D.substate i else 0

@[simp] theorem aliceState_total (mode : Outcome N) :
    (∑ o : Outcome N, aliceState D mode o) = D.rho := by
  classical
  rw [Fintype.sum_option]
  cases mode with
  | none => simp [aliceState]
  | some i =>
    simp only [aliceState, Option.some.injEq]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

theorem aliceState_positive (mode o : Outcome N) : (aliceState D mode o).PosSemidef := by
  cases o with
  | none =>
    cases mode with
    | none => simpa [aliceState] using D.rho_positive
    | some i => exact D.substate_le i
  | some i =>
    by_cases hi : mode = some i
    · simpa [aliceState, hi] using D.substate_positive i
    · simpa [aliceState, hi] using (Matrix.PosSemidef.zero : (0 : QuantumMatrix n).PosSemidef)

@[simp] theorem alice_active (i : Fin N) : aliceState D (some i) (some i) = D.substate i := by
  simp [aliceState]

@[simp] theorem alice_inactive (i : Fin N) : aliceState D (some i) none = D.rho - D.substate i := rfl

theorem active_mul_bobEffect_same {s : Finset (Fin N)} {i : Fin N} (hi : i ∈ s) :
    D.substate i * bobEffect D s (some i) = D.substate i := by
  rw [bobEffect_some, ite_eq_left hi, D.substate_supported]

theorem active_mul_bobEffect_other {s : Finset (Fin N)} (h : OrthogonalOffers D s)
    {i : Fin N} (hi : i ∈ s) {o : Outcome N} (hio : o ≠ some i) :
    D.substate i * bobEffect D s o = 0 := by
  cases o with
  | none =>
    rw [bobEffect_none, Matrix.mul_sub, mul_one]
    have he : D.substate i * offeredSum D s = D.substate i := by
      calc
        _ = D.substate i * D.projector i * offeredSum D s := by rw [D.substate_supported]
        _ = D.substate i := by
          rw [Matrix.mul_assoc, projector_mul_offeredSum D h hi, D.substate_supported]
    rw [he, sub_self]
  | some j =>
    rw [bobEffect_some]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj, ← D.substate_supported i, Matrix.mul_assoc,
        h i hi j hj (fun he => hio (congrArg some he.symm)), mul_zero]
    · rw [ite_eq_right hj, mul_zero]

/-- Probability of the active sender branch. -/
noncomputable def activationWeight (i : Fin N) : ℝ := (D.substate i).trace.re

/-- Marginal probability of an offered receiver label. -/
noncomputable def offerWeight (i : Fin N) : ℝ := (D.rho * D.projector i).trace.re

/-- The finite labelled Born weights before the local action maps. -/
noncomputable def bornWeight (mode : Outcome N) (s : Finset (Fin N)) (u v : Outcome N) : ℝ :=
  (aliceState D mode u * bobEffect D s v).trace.re

theorem bornWeight_nonneg {s : Finset (Fin N)} (h : OrthogonalOffers D s)
    (mode u v : Outcome N) : 0 ≤ bornWeight D mode s u v :=
  bornPairing_nonneg (aliceState_positive D mode u) (bobEffect_positive D h v)

theorem bornWeight_row (mode : Outcome N) (s : Finset (Fin N)) (u : Outcome N) :
    (∑ v : Outcome N, bornWeight D mode s u v) = (aliceState D mode u).trace.re := by
  simp only [bornWeight, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, bobEffect_total, mul_one]

theorem bornWeight_column (mode : Outcome N) (s : Finset (Fin N)) (v : Outcome N) :
    (∑ u : Outcome N, bornWeight D mode s u v) = (D.rho * bobEffect D s v).trace.re := by
  simp only [bornWeight, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, aliceState_total]

theorem bornWeight_total (mode : Outcome N) (s : Finset (Fin N)) :
    (∑ u : Outcome N, ∑ v : Outcome N, bornWeight D mode s u v) = 1 := by
  simp only [bornWeight_row, ← Complex.re_sum, ← Matrix.trace_sum, aliceState_total, D.rho_trace,
    Complex.one_re]

theorem active_probability (s : Finset (Fin N)) (i : Fin N) :
    (∑ v : Outcome N, bornWeight D (some i) s (some i) v) = activationWeight D i := by
  rw [bornWeight_row, alice_active]
  rfl

theorem offered_probability (mode : Outcome N) {s : Finset (Fin N)} {i : Fin N} (hi : i ∈ s) :
    (∑ u : Outcome N, bornWeight D mode s u (some i)) = offerWeight D i := by
  rw [bornWeight_column, bobEffect_some, ite_eq_left hi]
  rfl

theorem match_probability {s : Finset (Fin N)} {i : Fin N} (hi : i ∈ s) :
    bornWeight D (some i) s (some i) (some i) = activationWeight D i := by
  rw [bornWeight, alice_active, active_mul_bobEffect_same D hi]
  rfl

theorem match_given_activation {s : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ s) (hw : 0 < activationWeight D i) :
    bornWeight D (some i) s (some i) (some i) /
      (∑ v : Outcome N, bornWeight D (some i) s (some i) v) = 1 := by
  rw [match_probability D hi, active_probability, div_self hw.ne']

theorem active_other_probability {s : Finset (Fin N)} (h : OrthogonalOffers D s)
    {i : Fin N} (hi : i ∈ s) {v : Outcome N} (hv : v ≠ some i) :
    bornWeight D (some i) s (some i) v = 0 := by
  simp [bornWeight, active_mul_bobEffect_other D h hi hv]

theorem inactive_match_probability {s : Finset (Fin N)} {i : Fin N} (hi : i ∈ s) :
    bornWeight D (some i) s none (some i) = offerWeight D i - activationWeight D i := by
  rw [bornWeight, alice_inactive, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    active_mul_bobEffect_same D hi, bobEffect_some, ite_eq_left hi]
  rfl

theorem activationWeight_le_offerWeight (i : Fin N) : activationWeight D i ≤ offerWeight D i := by
  have ho : OrthogonalOffers D {i} := by simp [OrthogonalOffers]
  have h := bornWeight_nonneg D ho (some i) none (some i)
  rw [inactive_match_probability D (Finset.mem_singleton_self i)] at h
  exact sub_nonneg.mp h

#print axioms bobEffect_positive
#print axioms bornWeight_row
#print axioms bornWeight_column
#print axioms bornWeight_total
#print axioms match_given_activation
#print axioms active_other_probability
#print axioms activationWeight_le_offerWeight

end Journal.GeneralSteering
