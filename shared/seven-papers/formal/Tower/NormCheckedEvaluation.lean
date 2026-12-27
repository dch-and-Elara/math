import Tower.NormSeedRows
import Tower.EtaleDiagram

namespace Seven.Tower.Norm
open Seven.Descent Seven.Descent.Global
open Seven.Tower.RationalSites
noncomputable section

section Local
variable {A : Type} [AddCommGroup A] {a : Side} {p : ℕ}

abbrev QuarticImage (k : A →+ Squareclasses a p) (z : K a) : Prop :=
  Additive.ofMul (localize a p (cl z)) ∈ k.range

/-- Odd-degree Kummer point evaluation before choosing any archived
witness. Stoll, *Implementing 2-descent for Jacobians of hyperelliptic
curves*, §4, Lemmas 4.1 and 4.3 and the divisor norm description of
the x−T map (https://www.impan.pl/shop/publication/transaction/download/product/83397#page=6).

For nonzero d the coordinate change X = d*x, Y = d²*y gives the
separable monic quintic (`monic_equation`, `monic_quintic_data`,
`monic_separable_q`) with rational infinity and branch at zero.
Affine evaluation avoids the branch factors. For the pushforward of
a point from a quadratic étale algebra, c²+4*b ≠ 0 guarantees
étaleness. The nonzero abscissa norm and nonzero scaled norm keep
the divisor away from zero and the quartic branches. In the split
case the norm includes both components. -/
structure LocalPointFormulas (k : A →+ Squareclasses a p) (d : ℤ) : Prop where
  branch : QuarticImage k (-(d : K a)*theta a)
  real : p = 0 → ∀ x : ℤ, x ≠ 0 →
    IsSquare (a.curve (d : ℝ) (x : ℝ)) → (d : K a)*(x-theta a) ≠ 0 →
    QuarticImage k ((d : K a)*(x-theta a))
  padic : ∀ hp : p.Prime, let _ : Fact p.Prime := ⟨hp⟩
    ∀ x : ℤ, x ≠ 0 → IsSquare (a.curve (d : ℤ_[p]) (x : ℤ_[p])) →
    (d : K a)*(x-theta a) ≠ 0 → QuarticImage k ((d : K a)*(x-theta a))
  trace : ∀ hp : p.Prime, let _ : Fact p.Prime := ⟨hp⟩
    ∀ b c x y : ℤ, c^2 + 4*b ≠ 0 → x^2 + c*x*y - b*y^2 ≠ 0 →
    IsSquare (a.curve (d : Padic.Quad p b c) (Padic.qmk p b c x y)) →
    Ambient.scaledNorm a d b c x y ≠ 0 → QuarticImage k (Ambient.scaledNorm a d b c x y)

namespace LocalPointFormulas

variable {k : A →+ Squareclasses a p} {d : ℤ}

theorem witness (H : LocalPointFormulas k d) (hd : d ≠ 0)
    (w : Witness) (hp : p = 0 ∨ p.Prime) (point : w.Point a d p hp)
    (away : Global.Witness.avoidsZero w) (nz : w.squareclassRepresentative d (theta a) ≠ 0)
    (checked : Seven.Descent.Witness.check a d p w = true) :
    QuarticImage k (w.squareclassRepresentative d (theta a)) := by
  cases w with
  | branch => exact H.branch
  | real x =>
    have h := of_decide_eq_true checked
    exact H.real h.1 x away point nz
  | rational x e u y =>
    simp only [Seven.Descent.Witness.check,decide_eq_true_eq] at checked
    have prime := hp.resolve_left checked.1
    exact H.padic prime x away (point prime) nz
  | quadratic b c x y e u v s t =>
    simp only [Seven.Descent.Witness.check,decide_eq_true_eq] at checked
    have prime := hp.resolve_left checked.1
    have nd : (d : K a) ≠ 0 := Int.cast_ne_zero.mpr hd
    let w := Witness.quadratic b c x y e u v s t
    have eq : Ambient.scaledNorm a d b c x y = (d : K a)^2 * w.squareclassRepresentative d (theta a) :=
      scaled_quadratic_norm (d : K a) (theta a) b c x y e u v s t
    have mem := H.trace prime b c x y away.2 away.1 (point prime)
      (eq.trans_ne (mul_ne_zero (pow_ne_zero 2 nd) nz))
    unfold QuarticImage at mem
    rw [eq,pow_two,cl_mul (mul_ne_zero nd nd) nz,cl_mul nd nd,sq_id,one_mul] at mem
    exact mem

/-- Recover the checked archive-facing range assertion from the
point formulas and the archive's polynomial coefficient identity. -/
theorem evaluates {r : Run} {k : A →+ Squareclasses r.side p}
    (H : LocalPointFormulas k r.twist) (hd : r.twist ≠ 0) : Evaluates r k := by
  intro w hp point away nz checked
  unfold atPlace
  rw [Witness.eval_representativeCoeffs]
  exact H.witness hd w hp point away nz checked

theorem evaluates_of_eq (H : LocalPointFormulas k d) (hd : d ≠ 0)
    (r : Run) (ha : r.side = a) (ht : r.twist = d) :
    Evaluates r (ha.symm ▸ k) := by
  cases r with
  | mk side twist gens labels rows nullity =>
    change side = a at ha
    change twist = d at ht
    subst side
    subst twist
    exact H.evaluates hd

end LocalPointFormulas
end Local

section Etale
variable {A : Type} [AddCommGroup A] {a : Side} {v : RecordedPlace}
  {C : Coeff rational} {h : Ambient.Compatible C} {d : ℤ}

/-- Transport the standard real, local affine, trace, and branch
formulas along a map on actual local Picard points that commutes with
the two Kummer coordinates. This comparison is made for points, before
restriction to any archived witnesses. -/
theorem LocalPointFormulas.ofEtale (T : Ambient.Etale h a d)
    (k : A →+ Squareclasses a v.val.val)
    (points : Ambient.LocalPts C (Ambient.place v.val) →+ A)
    (natural : ∀ x, k (points x) = T.ev v (Ambient.connectLocal C (Ambient.place v.val) x)) :
    LocalPointFormulas k d := by
  have mem (z : K a) (hz : Ambient.Evaluates (T.ev v) z) : QuarticImage k z := by
    obtain ⟨x,hx⟩ := hz
    exact ⟨points x,(natural x).trans hx⟩
  exact ⟨mem _ (T.branchAt v),
    fun hv x nx hx nz => mem _ ((T.affine v).real hv x nx hx nz),
    fun hp x nx hx nz => mem _ ((T.affine v).padic hp x nx hx nz),
    fun hp b c x y sep nx hx nz => mem _ ((T.affine v).trace hp b c x y sep nx hx nz)⟩

end Etale

#print axioms LocalPointFormulas.evaluates
#print axioms LocalPointFormulas.ofEtale
end
end Seven.Tower.Norm
