import Descent.FirstPairResidues
import Mathlib.RingTheory.AdicCompletion.LocalRing

namespace Seven.Descent.FirstPair

noncomputable section

abbrev completeAt (I : Ideal O) := AdicCompletion I O

def LocalSquare (I : Ideal O) (x : O) : Prop :=
  IsSquare (algebraMap O (completeAt I) x)

theorem reduce_square {I : Ideal O} {x : O} (h : LocalSquare I x) : SquareAt I x := by
  obtain ⟨r,hr⟩ := h
  refine ⟨AdicCompletion.evalOneₐ I r, ?_⟩
  rw [← map_mul, ← hr]
  rfl

theorem completion_unit {I : Ideal O} [I.IsMaximal] {x : O} (hx : x ∉ I) :
    IsUnit (algebraMap O (completeAt I) x) := by
  let f := algebraMap O (completeAt I)
  let J := I.map f
  let _ : IsAdicComplete J (completeAt I) :=
    AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  let q := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  have hne : q x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective ((q x)⁻¹)
  have hmem : x*b-1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    rw [map_sub,map_one,map_mul,show q b = _ from hb,mul_inv_cancel₀ hne,sub_self]
  apply isUnit_of_mul_isUnit_left (y := f b)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson J
  simpa [f,map_mul] using (Ideal.mem_map_of_mem f hmem)

theorem local_square_iff {I : Ideal O} [I.IsMaximal] {x : O}
    (h2 : (2 : O) ∉ I) (hx : x ∉ I) : LocalSquare I x ↔ SquareAt I x := by
  refine ⟨reduce_square, ?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hu : u ∉ I := by
    intro hh
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh, zero_mul] at hb
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  have he : x - u^2 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_pow,sq,← hb,sub_self]
  let f := algebraMap O (completeAt I)
  let J := I.map f
  let _ : IsAdicComplete J (completeAt I) :=
    AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  have ht : IsUnit (2 : completeAt I) := by simpa [map_ofNat] using completion_unit h2
  apply square_of_unit_derivative (I := J) (ht.mul (completion_unit hu))
  simpa [f] using (Ideal.mem_map_of_mem f he)

theorem Reduction.lift_iff {p : ℕ} [Fact p.Prime] [Fact (¬IsSquare (3 : ZMod p))]
    {g x : O} (a : Reduction p g) (h2 : (2 : k p) ≠ 0) (hx : a.map x ≠ 0) :
    LocalSquare (principal g) x ↔ SquareAt (principal g) x := by
  let _ := a.maximal
  apply local_square_iff _ ((a.nonzero_iff _).mpr hx)
  rw [a.nonzero_iff,map_ofNat]
  exact h2

theorem local_theta :
    LocalSquare (principal gammaP) theta ∧ ¬LocalSquare (principal mateP) theta ∧
    LocalSquare (principal gammaQ) theta ∧ ¬LocalSquare (principal mateQ) theta := by
  rw [P₀.lift_iff (by decide +kernel) (by rw [P₀_values.1]; decide +kernel),
    Q₀.lift_iff (by decide +kernel) (by rw [Q₀_values.1]; decide +kernel)]
  exact ⟨theta_marks.1,mt reduce_square theta_marks.2.1,theta_marks.2.2.1,
    mt reduce_square theta_marks.2.2.2⟩

theorem local_correction :
    LocalSquare (principal gammaP) y ∧ LocalSquare (principal gammaQ) y := by
  exact ⟨(P₀.lift_iff (by decide +kernel) ((P₀.nonzero_iff _).mp y_marked.1)).mpr y_marked.2.1,
    (Q₀.lift_iff (by decide +kernel) ((Q₀.nonzero_iff _).mp y_marked.2.2.1)).mpr y_marked.2.2.2⟩

theorem local_cross :
    ¬LocalSquare (principal gammaP) gammaQ ∧ ¬LocalSquare (principal mateP) gammaQ ∧
    ¬LocalSquare (principal gammaQ) gammaP ∧ ¬LocalSquare (principal mateQ) gammaP :=
  ⟨mt reduce_square cross_nonsquare.1,mt reduce_square cross_nonsquare.2.1,
    mt reduce_square cross_nonsquare.2.2.1,mt reduce_square cross_nonsquare.2.2.2⟩

end
end Seven.Descent.FirstPair
