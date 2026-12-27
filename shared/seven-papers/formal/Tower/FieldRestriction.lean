import Tower.FieldLaws

namespace Seven.Tower.Curves
open Primes Primes.Data Jacobian Seven.Tower.Norm Seven.Tower.Isogeny
open Seven.Tower.RationalSites Seven.Tower.Ambient Seven.Tower.NormReview
open Seven.Descent Seven.Descent.Global Seven.Characters
noncomputable section
attribute [local instance] Primes.Data.normNumberField

/-- Transport of the two-torsion representatives leaves their values
unchanged when only the defining character has been rewritten. -/
theorem char_transport (C : Coeff RationalSites.rational) (χ ψ : Absolute → Bool)
    (h : χ = ψ) (eq : C.twist χ = C.twist ψ)
    (z : (raw (C.twist χ)).cycles) (hz : ∀ g, (2:ℕ) • z.val g = 0) :
    ∃ (y : (raw (C.twist ψ)).cycles) (hy : ∀ g, (2:ℕ) • y.val g = 0),
      transferH eq (cocycleClass _ z hz) = cocycleClass _ y hy ∧
      ∀ g, y.val g = z.val g := by
  subst ψ
  exact ⟨z,hz,rfl,fun _ => rfl⟩

variable (V : Concrete) (D : Data) (m : ℕ)

abbrev lifted := Jacobian.geometric.weil (RationalSites.signature D (m+2))

/-- The Shapiro component at the identity, with the same Weil labels. -/
def component (z : (raw (lifted D m)).cycles) (hz : ∀ g, (2:ℕ) • z.val g = 0)
    (g : D.Gamma (m+2)) : Dual.Signs :=
  V.left.bits ⟨(show Cube (m+2) → Pic L from z.val g.val) 0, by
    exact congrFun (show (2:ℕ) • (show Cube (m+2) → Pic L from z.val g.val) = 0 from hz g.val) 0⟩

/-- General Kummer readout for classes represented by genuine two-torsion
cocycles over the Weil restriction. No reference to a rational twist or
a restriction map occurs in this hypothesis. -/
def ReadAtZero (q : TopCoordinate D m) : Prop :=
  ∀ (z : (raw (lifted D m)).cycles) (hz : ∀ g, (2:ℕ) • z.val g = 0)
    (u : K .J), u ≠ 0 → ∀ U : Roots (labels .J) u,
    (∀ g : D.Gamma (m+2), component V D m z hz g = U.signs g.val) →
    q (cocycleClass _ z hz) =
      Additive.ofMul (cl (D.embed (m+2) originalEmbedding u))

theorem natural_from_component (Kum : KummerTheorem)
    (avoid : ¬D.good 85121) (q : TopCoordinate D m) (read : ReadAtZero V D m q)
    (a : Cube (m+2)) (d : ℚ) (hd : d ≠ 0)
    (eq : d = D.twist a) (x : H (left d)) :
    q (raiseH avoid eq x) =
      Additive.ofMul (sqMap (D.embed (m+2) originalEmbedding)
        ((V.leftChart Kum d hd).squareclasses x).toMul) := by
  let E := V.leftChart Kum d hd
  obtain ⟨u,hu⟩ := quotient_sq_surjective _ (E.squareclasses x).toMul
  have he : E.squareclasses x = Additive.ofMul (cl (u : K .J)) :=
    (congrArg Additive.ofMul hu.symm).trans (congrArg Additive.ofMul (cl_unit u).symm)
  let U := chooseRoots (labels .J) (u : K .J)
  obtain ⟨z,hz,hx,labels'⟩ := (E.read _ u.ne_zero U x).mp he
  change q (raiseH avoid eq x) = Additive.ofMul (sqMap _ (E.squareclasses x).toMul)
  rw [he]
  change _ = Additive.ofMul (sqMap (D.embed (m+2) originalEmbedding) (cl (u : K .J)))
  rw [sqMap_cl]
  have hchar := (congrArg character eq).trans (char_eq D avoid a)
  obtain ⟨y,hy,ht,yz⟩ := char_transport Jacobian.geometric _ _ hchar (line_eq avoid eq) z hz
  rw [hx,raiseH,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  erw [ht,map_cocycleClass]
  apply read _ _ _ u.ne_zero U
  intro g
  refine Eq.trans ?_ (labels' g.val)
  apply congrArg V.left.bits
  apply Subtype.ext
  change entry a 0 • (show Pic L from y.val g.val) = z.val g.val
  rw [entry_zero_right,one_zsmul]
  exact yz _

end
#print axioms natural_from_component
end Seven.Tower.Curves
