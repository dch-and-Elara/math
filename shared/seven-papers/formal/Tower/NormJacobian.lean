import Tower.GeometricPoints
import Tower.NormCharacter
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

open NumberField
namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Primes.Data
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 90000

variable (D : Primes.Data) (n : ℕ)

def placeField : D.AllPlaces n → Type
  | .inl v => v.Completion
  | .inr v => v.maximalIdeal.adicCompletion (D.K n)

instance placeField_field (v : D.AllPlaces n) : Field (placeField D n v) := by
  cases v with
  | inl v => exact (inferInstance : Field v.Completion)
  | inr v => exact (inferInstance : Field (v.maximalIdeal.adicCompletion (D.K n)))

instance placeField_algebra (v : D.AllPlaces n) : Algebra (D.K n) (placeField D n v) := by
  cases v with
  | inl v => exact (inferInstance : Algebra (D.K n) v.Completion)
  | inr v => exact (inferInstance : Algebra (D.K n) (v.maximalIdeal.adicCompletion (D.K n)))

abbrev placeClosure (v : D.AllPlaces n) := AlgebraicClosure (placeField D n v)
abbrev placeGal (v : D.AllPlaces n) := Gal(placeClosure D n v / placeField D n v)

/-- A chosen extension of each actual completion embedding to the
algebraic closure used by the project's geometric Picard group. -/
def placeIncl (v : D.AllPlaces n) : L →ₐ[D.K n] placeClosure D n v := IsAlgClosed.lift

def overBase (v : D.AllPlaces n) (g : placeGal D n v) :
    placeClosure D n v →ₐ[D.K n] placeClosure D n v where
  __ := g.toRingEquiv.toRingHom
  commutes' x := by
    rw [IsScalarTower.algebraMap_apply (D.K n) (placeField D n v)]
    exact g.commutes _

private def restrictVia {K E H : Type} [Field K] [Field E] [Field H]
    [Algebra K E] [Algebra K H] [Normal K E] (i : E →ₐ[K] H) (g : H →ₐ[K] H) : Gal(E/K) :=
  let _ : Algebra E H := i.toAlgebra
  g.restrictNormal' E

private theorem restrictVia_commutes {K E H : Type} [Field K] [Field E] [Field H]
    [Algebra K E] [Algebra K H] [Normal K E] (i : E →ₐ[K] H) (g : H →ₐ[K] H) (x : E) :
    i (restrictVia i g x) = g (i x) := by
  let _ : Algebra E H := i.toAlgebra
  exact AlgHom.restrictNormal_commutes g E x

def placeRestrict (v : D.AllPlaces n) (g : placeGal D n v) : D.Gamma n := by
  let gK := restrictVia (placeIncl D n v) (overBase D n v g)
  exact ⟨gK.restrictScalars ℚ,(IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    (fun x h => gK.commutes ⟨x,h⟩)⟩

theorem place_commutes (v : D.AllPlaces n) (g : placeGal D n v) (x : L) :
    placeIncl D n v ((placeRestrict D n v g).val x) = g (placeIncl D n v x) :=
  restrictVia_commutes (placeIncl D n v) (overBase D n v g) x

theorem placeRestrict_mul (v : D.AllPlaces n) (g h : placeGal D n v) :
    placeRestrict D n v (g*h) = placeRestrict D n v g * placeRestrict D n v h := by
  apply Subtype.ext
  ext x
  apply (placeIncl D n v).injective
  change placeIncl D n v ((placeRestrict D n v (g*h)).val x) =
    placeIncl D n v ((placeRestrict D n v g).val ((placeRestrict D n v h).val x))
  rw [place_commutes,place_commutes,place_commutes,AlgEquiv.mul_apply]

def actualSites : Sites := D.sites n (placeGal D n) (placeRestrict D n)

def placeAction (v : D.AllPlaces n) (g : placeGal D n v) :
    Pic (placeClosure D n v) →+ Pic (placeClosure D n v) := send g.toRingEquiv.toRingHom

def actual (d : ℚ) : Coeff (actualSites D n) :=
  { M := Pic L
    ab := inferInstance
    act := fun g => Coeff.signedAct (fun t : Absolute => send t.toRingEquiv.toRingHom)
      (RationalSites.character d) g.val
    L := fun v => Pic (placeClosure D n v)
    abv := fun _ => inferInstance
    embed := fun v => send (placeIncl D n v).toRingHom
    localAct := fun v g => Coeff.signedAct (placeAction D n v)
      (fun h => RationalSites.character d (placeRestrict D n v h).val) g }

private theorem root_action (d : ℚ) (g : Absolute) :
    g (RationalSites.root d) = if RationalSites.character d g then
      -RationalSites.root d else RationalSites.root d := by
  classical
  have he : g (RationalSites.root d)^2 = RationalSites.root d^2 := by
    rw [← map_pow,RationalSites.sq,g.commutes]
  by_cases h : g (RationalSites.root d) = RationalSites.root d
  · simp [RationalSites.character,h]
  · simp [RationalSites.character,(sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h]

theorem character_product {d e : ℚ} (hd : d ≠ 0) (he : e ≠ 0) (g : Absolute) :
    RationalSites.character (d*e) g = (RationalSites.character d g ^^ RationalSites.character e g) := by
  classical
  let z := RationalSites.root d * RationalSites.root e
  have hs : z^2 = algebraMap ℚ L (d*e) := by dsimp [z]; rw [mul_pow,RationalSites.sq,RationalSites.sq,map_mul]
  have hn : z ≠ 0 := by
    intro h
    have h0 : z^2 = 0 := by simp [h]
    exact ((map_ne_zero (algebraMap ℚ L)).mpr (mul_ne_zero hd he)) (hs.symm.trans h0)
  have neg : -z ≠ z := neg_ne_self.mpr hn
  rw [RationalSites.root_independent hs]
  change decide (g (RationalSites.root d * RationalSites.root e) ≠ z) = _
  rw [map_mul,root_action d g,root_action e g]
  have hz0 : RationalSites.root d * RationalSites.root e = z := rfl
  cases RationalSites.character d g <;> cases RationalSites.character e g <;> simp [hz0,neg]

theorem actual_twist {d : ℚ} (hd : d ≠ 0) (avoid : ¬ D.good 85121) :
    (actual D n d).twist (D.stepSign n) = actual D n (d * D.radicand n) := by
  have hn : D.radicand n ≠ 0 := by
    intro h
    have hz : D.radical n = 0 := by
      have he := D.sq_radical n
      rw [h,map_zero] at he
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp he
    exact ((D.tower avoid).2.2.1 n).1 (hz.symm ▸ (D.K n).zero_mem)
  have sign (g : D.Gamma n) : RationalSites.character (D.radicand n) g.val = D.stepSign n g :=
    RationalSites.root_independent (D.sq_radical n) _
  have comm {M : Type} [AddCommGroup M] (f : M →+ M) (a b : Bool) :
      (if b then -(if a then -f else f) else (if a then -f else f)) =
        if (a ^^ b) then -f else f := by cases a <;> cases b <;> simp
  unfold actual Coeff.twist
  congr 1
  · funext g
    simp only [Coeff.signedAct,character_product hd hn,sign,comm]
  · funext v g
    simp only [Coeff.signedAct,character_product hd hn,sign,comm]
    rfl

theorem actual_equivariant (d : ℚ) (v : D.AllPlaces n) (g : placeGal D n v) (x : Pic L) :
    (actual D n d).embed v ((actual D n d).act (placeRestrict D n v g) x) =
      (actual D n d).localAct v g ((actual D n d).embed v x) := by
  let h := placeRestrict D n v g
  have eq : (placeIncl D n v).toRingHom.comp h.val.toRingEquiv.toRingHom =
      g.toRingEquiv.toRingHom.comp (placeIncl D n v).toRingHom := RingHom.ext (place_commutes D n v g)
  have he : send (placeIncl D n v).toRingHom (send h.val.toRingEquiv.toRingHom x) =
      send g.toRingEquiv.toRingHom (send (placeIncl D n v).toRingHom x) := by rw [comp,comp,eq]
  change send (placeIncl D n v).toRingHom (Coeff.signedAct
      (fun t : Absolute => send t.toRingEquiv.toRingHom) (RationalSites.character d) h.val x) = _
  change _ = Coeff.signedAct (placeAction D n v)
    (fun t => RationalSites.character d (placeRestrict D n v t).val) g
      (send (placeIncl D n v).toRingHom x)
  unfold Coeff.signedAct
  change send (placeIncl D n v).toRingHom ((if RationalSites.character d h.val then
    -send h.val.toRingEquiv.toRingHom else send h.val.toRingEquiv.toRingHom) x) =
    (if RationalSites.character d h.val then -placeAction D n v g else placeAction D n v g)
      (send (placeIncl D n v).toRingHom x)
  cases e : RationalSites.character d h.val
  · simpa only [Bool.false_eq_true,↓reduceIte,placeAction] using he
  · simpa only [↓reduceIte,AddMonoidHom.neg_apply,map_neg,placeAction] using
      congrArg Neg.neg he

theorem placeSign_of_square (v : D.AllPlaces n)
    (square : IsSquare (algebraMap (D.K n) (placeField D n v)
      (algebraMap ℚ (D.K n) (D.radicand n)))) (g : placeGal D n v) :
    D.stepSign n (placeRestrict D n v g) = false := by
  obtain ⟨x,hx⟩ := square
  let z := placeIncl D n v (D.radical n)
  let y := algebraMap (placeField D n v) (placeClosure D n v) x
  have hz : z^2 = y^2 := by
    dsimp [z,y]
    rw [← map_pow,← map_pow,D.sq_radical,sq,← hx]
    rw [IsScalarTower.algebraMap_apply ℚ (D.K n) L,AlgHom.commutes,
      IsScalarTower.algebraMap_apply (D.K n) (placeField D n v)]
  have hg : g z = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h | h
    · rw [h]; exact g.commutes x
    · rw [h,map_neg,g.commutes]
  classical
  exact decide_eq_false (fun h => h ((placeIncl D n v).injective ((place_commutes D n v g _).trans hg)))

theorem actual_split_outside (d : ℚ) (v : D.AllPlaces n)
    (square : IsSquare (algebraMap (D.K n) (placeField D n v)
      (algebraMap ℚ (D.K n) (D.radicand n)))) :
    ((actual D n d).completion (D.stepSign n) v).Outside :=
  Coeff.split_outside _ _ (placeSign_of_square D n v square)

end
#print axioms place_commutes
#print axioms placeRestrict_mul
#print axioms actual_equivariant
#print axioms actual_twist
#print axioms actual_split_outside
end Seven.Tower.Jacobian
