import Tower.UniformWitness

namespace Seven.Tower.Uniform
open Polynomial
noncomputable section
set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] (I : Ideal R)

def residueUnit (x : R) : Prop := Ideal.Quotient.mk I x ≠ 0

/-- Residue character and the normalized class of an integral local
element, with the rational prime as the chosen uniformizer. -/
structure OddCoordinates (π : R) where
  sign : R → Sign
  value : R → Coord
  residue : ∀ x y, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y → sign x = sign y
  mul : ∀ x y, residueUnit I x → residueUnit I y → sign (x*y) = sign x * sign y
  one : sign 1 = 1
  unit : ∀ x, residueUnit I x → value x = coord false (readBit (sign x))
  once : ∀ x, residueUnit I x → value (π*x) = coord true (readBit (sign x))

namespace OddCoordinates
variable [I.IsMaximal] [HenselianRing R I] {I} {π : R} (C : OddCoordinates I π)

lemma unit_mul {x y : R} (hx : residueUnit I x) (hy : residueUnit I y) : residueUnit I (x*y) := by
  let _ := Ideal.Quotient.field I
  simpa only [residueUnit,map_mul] using mul_ne_zero hx hy

lemma factor_unit {x y : R} (h : residueUnit I (x*y)) : residueUnit I x ∧ residueUnit I y := by
  simp only [residueUnit,map_mul] at h ⊢
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

lemma transfer_unit {x y : R} (he : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) :
    residueUnit I x ↔ residueUnit I y := by rw [residueUnit,residueUnit,he]

variable (σ : R ≃+* R) (r c s : R)

def otherQuad : R[X] := (X-Polynomial.C c)*(X-Polynomial.C (σ c))

def ramifiedRhs (x : R) := (π*s)*x*(x-r)*(x-σ r)*(otherQuad σ c).eval x

/-- The point evaluation clauses are the torsion and conjugate-point
clauses of descent. The abscissa and ordinate are constructed below. -/
structure SplitEvaluation (U : Subgroup SplitCoord) : Prop where
  branch : (C.value (-(π*s)*r),C.value (-(π*s)*c)) ∈ U
  point : ∀ x y, y^2 = ramifiedRhs (π := π) σ r c s x →
    x ≠ 0 → y ≠ 0 → x-r ≠ 0 → x-σ r ≠ 0 → x-c ≠ 0 → x-σ c ≠ 0 →
    (C.value ((x-r)*(σ x-r)),C.value ((x-c)*(σ x-c))) ∈ U

theorem branch_in (U : Subgroup SplitCoord) (E : C.SplitEvaluation σ r c s U)
    (hr : residueUnit I (-s*r)) (hc : residueUnit I (-s*c))
    (sr : C.sign (-s*r) = 1) (sc : C.sign (-s*c) = tok true) :
    branchCoord ∈ U := by
  have h := E.branch
  rw [show -(π*s)*r = π*(-s*r) by ring,show -(π*s)*c = π*(-s*c) by ring,
    C.once _ hr,C.once _ hc,sr,sc,read_one,read_tok] at h
  exact h

theorem trace_in [IsDomain R] (U : Subgroup SplitCoord) (E : C.SplitEvaluation σ r c s U)
    (hπ : π ∈ I) (hnπ : π ≠ 0) (h2 : (2 : R) ∉ I)
    (simple : residueUnit I (s*r*(r-σ r)*(otherQuad σ c).eval r))
    (invol : ∀ x, σ (σ x) = x)
    (stable : ∀ x, residueUnit I x → residueUnit I (σ x))
    (invariant : ∀ x, C.sign (σ x) = C.sign x)
    (ss : C.sign s = 1) (sr : C.sign r = 1) :
    ∃ l, traceCoord l ∈ U := by
  let Q := otherQuad σ c
  obtain ⟨t,u,ht,hu,he,hpt⟩ := conjugate_point I Q hπ h2 simple
  let x := r+π*t
  let q := Ideal.Quotient.mk I
  have qx : q x = q r := by
    have h0 : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
    simp [x,map_add,map_mul,h0]
  change residueUnit I t at ht
  change q u = 1 at hu
  change u^2 = s*x*t*(x-σ r)*Q.eval x at he
  have hs₀ := (factor_unit (factor_unit (factor_unit simple).1).1).1
  have hr₀ := (factor_unit (factor_unit (factor_unit simple).1).1).2
  have hd₀ := (factor_unit (factor_unit simple).1).2
  have hq₀ := (factor_unit simple).2
  have hxu := (transfer_unit qx).mpr hr₀
  have hdu : residueUnit I (x-σ r) :=
    (transfer_unit (by simp only [map_sub]; exact congrArg (· - q (σ r)) qx)).mpr hd₀
  have qQ (z : R) : Q.eval z = (z-c)*(z-σ c) := by simp [Q,otherQuad]
  have hqu : residueUnit I (Q.eval x) := (transfer_unit
    (by rw [qQ,qQ,map_mul,map_mul,map_sub,map_sub,map_sub,map_sub,qx])).mpr hq₀
  have hc := factor_unit (qQ x ▸ hqu)
  have hU : C.sign (u^2) = 1 := C.residue _ _ (by rw [map_pow,hu,one_pow,map_one]) |>.trans C.one
  have hX := (C.residue x r qx).trans sr
  rw [he,C.mul _ _ (unit_mul (unit_mul (unit_mul hs₀ hxu) ht) hdu) hqu,
    C.mul _ _ (unit_mul (unit_mul hs₀ hxu) ht) hdu,C.mul _ _ (unit_mul hs₀ hxu) ht,
    C.mul _ _ hs₀ hxu,ss,hX,one_mul,one_mul,← C.mul _ _ ht hdu] at hU
  have kill (a : Sign) : a*a = 1 := by
    rw [← tok_read a,← tok_xor,Bool.xor_self,tok_false]
  have same : C.sign (t*(x-σ r)) = C.sign (Q.eval x) := by
    calc
      _ = (C.sign (t*(x-σ r))*C.sign (Q.eval x))*C.sign (Q.eval x) := by
        rw [mul_assoc,kill,mul_one]
      _ = _ := by rw [hU,one_mul]
  have changeFactor (z : R) : σ x-z = σ (x-σ z) := by rw [map_sub,invol]
  have hx : x-r = π*t := by dsimp [x]; ring
  have nz {w : R} (hw : residueUnit I w) : w ≠ 0 := fun e => hw (by rw [e,map_zero])
  have hn : u ≠ 0 := nz (hu.trans_ne one_ne_zero)
  have W := E.point x (π*u) hpt (nz hxu) (mul_ne_zero hnπ hn)
    (hx.trans_ne (mul_ne_zero hnπ (nz ht))) (nz hdu) (nz hc.1) (nz hc.2)
  rw [changeFactor r,changeFactor c,hx,mul_assoc,
    C.once _ (unit_mul ht (stable _ hdu)),C.unit _ (unit_mul hc.1 (stable _ hc.2)),
    C.mul _ _ ht (stable _ hdu),C.mul _ _ hc.1 (stable _ hc.2),invariant,invariant,
    ← C.mul _ _ ht hdu,← C.mul _ _ hc.1 hc.2,← qQ x,← same] at W
  exact ⟨_,W⟩

end OddCoordinates

#print axioms OddCoordinates.branch_in
#print axioms OddCoordinates.trace_in
end
end Seven.Tower.Uniform
