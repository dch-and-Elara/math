import Tower.NormTower
import Tower.NormBranchTransport

open NumberField
namespace Seven.Tower.Jacobian
open Seven.Tower.Norm
noncomputable section
attribute [local instance] Primes.Data.normNumberField

variable {D : Primes.Data} {n : ℕ} {d : ℚ} {V : Type} [Fintype V]

abbrev ActualArithmetic (D : Primes.Data) (n : ℕ) (d : ℚ) (V : Type) [Fintype V] :=
  (actual D n d).Arithmetic (D.stepSign n) D n V

theorem actual_local_law (d : ℚ) (v : D.AllPlaces n) (g h : placeGal D n v)
    (x : Pic (placeClosure D n v)) :
    (actual D n d).localAct v (g*h) x =
      (actual D n d).localAct v g ((actual D n d).localAct v h x) := by
  let act := placeAction D n v
  let χ := fun g : placeGal D n v => RationalSites.character d (placeRestrict D n v g).val
  have hm : χ (g*h) = (χ g ^^ χ h) := by
    dsimp [χ]
    rw [placeRestrict_mul,Subgroup.coe_mul,RationalSites.character_mul]
  have ha : ∀ y, act (g*h) y = act g (act h y) := by
    intro y
    exact (comp h.toRingEquiv.toRingHom g.toRingEquiv.toRingHom y).symm
  change Coeff.signedAct act χ (g*h) x = Coeff.signedAct act χ g (Coeff.signedAct act χ h x)
  unfold Coeff.signedAct
  rw [hm]
  cases eg : χ g <;> cases eh : χ h <;> simp [ha,map_neg]

theorem actual_local_one (d : ℚ) (v : D.AllPlaces n) (x : Pic (placeClosure D n v)) :
    (actual D n d).localAct v (1 : placeGal D n v) x = x := by
  have hh : placeRestrict D n v 1 = 1 := by
    have h : placeRestrict D n v 1 = placeRestrict D n v 1 * placeRestrict D n v 1 := by
      simpa only [one_mul] using placeRestrict_mul D n v 1 1
    exact (mul_left_cancel ((mul_one _).trans h)).symm
  have he : RationalSites.character d (placeRestrict D n v 1).val = false := by
    rw [hh]
    simp [RationalSites.character]
  change Coeff.signedAct (placeAction D n v)
    (fun g => RationalSites.character d (placeRestrict D n v g).val) 1 x = x
  have hi : (1 : placeGal D n v).toRingEquiv.toRingHom = RingHom.id _ :=
    RingHom.ext fun _ => rfl
  simpa only [Coeff.signedAct,he,Bool.false_eq_true,↓reduceIte,placeAction,hi] using id x

/-- For an actual nonsplit completion the connecting cocycles are
computed in its geometric Picard group. The only geometric input here
is surjectivity of multiplication by two over the algebraic closure. -/
def actualGeometry (d : ℚ) (v : D.AllPlaces n) (avoid : ¬ D.good 85121)
    (s : placeGal D n v) (hs : D.stepSign n (placeRestrict D n v s) = true)
    (half : ∀ x : Pic (placeClosure D n v), ∃ y, y+y = x) :
    Geometric ((actual D n d).completion (D.stepSign n) v).q := by
  let action : placeGal D n v → Pic (placeClosure D n v) →+ Pic (placeClosure D n v) :=
    (actual D n d).localAct v
  exact Coeff.geometry action (fun g => D.stepSign n (placeRestrict D n v g))
    (actual_local_law d v) (actual_local_one d v)
    (fun g h => by rw [placeRestrict_mul,D.sign_mul n avoid]) s hs half

/-- The exact sequences for the Picard-group coefficient system over
the number field and its actual completions. On the right-hand side
the character twist is identified with the product twisting parameter. -/
def actualLink (H : ActualArithmetic D n d V) (hd : d ≠ 0) (avoid : ¬ D.good 85121)
    (site : ∀ v, H.site v = Sum.map (fun w => w) Subtype.val (H.support.label v))
    (formula : H.isogeny_formula) :
    Link D n V (actual D n d).Classes (actual D n (d * D.radicand n)).Classes
      ((actual D n d).induced (D.stepSign n)).Classes where
  Gv := placeGal D n
  res := placeRestrict D n
  C := actual D n d
  E := H
  site := site
  a := AddEquiv.refl _
  b := (show ∀ C E : Coeff (actualSites D n), C = E → C.Classes ≃+ E.Classes from by
    rintro C _ rfl
    exact AddEquiv.refl _) _ _ (actual_twist D n hd avoid)
  u := AddEquiv.refl _
  isogeny := formula

theorem actual_fresh_order (j : ℕ) {d : ℚ} (H : ActualArithmetic D (j+2) d V)
    [Finite (actual D (j+2) d).Classes]
    [Finite ((actual D (j+2) d).twist (D.stepSign (j+2))).Classes]
    [Finite ((actual D (j+2) d).global (D.stepSign (j+2))).A]
    [Finite ((actual D (j+2) d).global (D.stepSign (j+2))).B]
    (avoid : ¬ D.good 85121) (formula : H.isogeny_formula)
    (signs : Signs (D.P j) ∧ Signs (D.Q j))
    (left : ∀ w, Step.finitePlace (D.prP j) w ∈ H.step.support.finite)
    (right : ∀ w, Step.finitePlace (D.prQ j) w ∈ H.step.support.finite)
    (outside : ∀ v, ¬ H.step.over v (D.P j) → ¬ H.step.over v (D.Q j) →
      (H.step.places v).Outside)
    (atLeft : ∀ v, H.step.over v (D.P j) → (H.step.places v).Good (D.P j) (D.residue (j+2) (D.P j)))
    (atRight : ∀ v, H.step.over v (D.Q j) → (H.step.places v).Good (D.Q j) (D.residue (j+2) (D.Q j))) :
    Nat.card ((actual D (j+2) d).induced (D.stepSign (j+2))).Classes =
      Nat.card (actual D (j+2) d).Classes *
        Nat.card ((actual D (j+2) d).twist (D.stepSign (j+2))).Classes * 2^(2^(j+3)-2 : ℕ) :=
  H.fresh_order j avoid formula signs (H.step.higher_of_places j avoid left right outside atLeft atRight)

end
#print axioms actualLink
#print axioms actualGeometry
#print axioms actual_fresh_order
end Seven.Tower.Jacobian
