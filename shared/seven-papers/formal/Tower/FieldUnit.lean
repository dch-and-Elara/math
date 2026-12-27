import Tower.FieldRecorded
import Tower.UniformSquareChart

namespace Seven.Tower.Curves
open Seven.Tower.Norm Seven.Descent Seven.Descent.Global Seven.Tower.Uniform
open Seven.Tower.Isogeny
noncomputable section
set_option maxHeartbeats 500000

theorem unit_bit {p : ℕ} {f : OddFactor} (h : OddField .J p f)
    (w : Global.Place .J) (eq : w.g = piOf .J f) (x : Sq w.L)
    (hx : ∃ u : w.Ringˣ, x = cl (algebraMap w.Ring w.L u.val)) :
    x = 1 ∨ x = Global.component w f 2 := by
  classical
  obtain ⟨u,rfl⟩ := hx
  have ho : (2 : O .J) ∉ ideal w.g := by rw [eq]; exact h.two
  let e := completionCoordinates w ho (completionGenerator w)
  have hu : e (cl (algebraMap w.Ring w.L u.val)) =
      ((1 : Sign), completionSign w u) := by
    have a := squareCoordinates_apply (K:=w.L) (completionGenerator w) (completionSign w) u 0
    simp only [pow_zero,mul_one,Nat.cast_zero] at a
    exact a
  have hn : ¬ w.g ∣ nrep .J f := by
    rw [eq]
    exact fun hh => h.nunit (Ideal.mem_span_singleton.mpr hh)
  have hs : ¬ Global.SquareAt (ideal w.g) (nrep .J f) := by rw [eq]; exact h.nonsq
  have hr : e (Global.component w f 2) = coord false true := by
    have a := coordinate_unit w (completionGenerator w) _ hn
    rw [decide_eq_true hs] at a
    change squareCoordinates _ _ (sqMap w.embed (cl (nrep .J f : K .J))) = _ at a
    rw [sqMap_cl] at a
    simp [Global.component,piece]
    exact a
  cases hb : readBit (completionSign w u)
  · left
    apply e.injective
    rw [hu,map_one,← tok_read (completionSign w u),hb]
    rfl
  · right
    apply e.injective
    rw [hu,hr,← tok_read (completionSign w u),hb]
    rfl

/-- The good odd Kummer image has a unit representative in each
factor. No local decoder occurs in this good-reduction input. -/
def GoodUnits {V : Concrete} {Kum : KummerTheorem} (C : Charts V Kum) : Prop :=
  ∀ (t : ℤ) (nt : t ≠ 0) (v : RecordedPlace) (q : ℕ) (eq : v.val.val = q+1),
    v.val.val.Prime → v.val.val ≠ 2 → (monicQuintic .J (t : ZMod v.val.val)).Separable → ∀ x,
    let c := (C.jac t nt).ev v (Ambient.connectLocal (Ambient.left t) (Ambient.place v.val) x)
    ∀ w : Above .J (q+1), ∃ u : w.val.Ringˣ,
      (show Fibre .J (q+1) from eq ▸ c.toMul) w = cl (algebraMap w.val.Ring w.val.L u.val)

theorem decode_unit {q : ℕ} {fs : List OddFactor} (frame : OddFrame .J (q+1) fs)
    (h1 : fs.length = 1) (c : Additive (Fibre .J (q+1)))
    (hu : ∀ w : Above .J (q+1), ∃ u : w.val.Ringˣ,
      c.toMul w = cl (algebraMap w.val.Ring w.val.L u.val)) :
    c = 0 ∨ c = (oddDecoder frame).read 2 := by
  let w := frame.slots.symm ⟨0,by omega⟩
  have unique (v : Above .J (q+1)) : v = w := by
    apply frame.slots.injective
    apply Fin.ext
    omega
  have hw : (frame.slots w).val = 0 := by omega
  have h := unit_bit (frame.valid _ (List.getElem_mem ..)) w.val (frame.match_g w) _ (hu w)
  rcases h with h|h
  · left
    apply Additive.toMul.injective
    funext v
    rw [unique v]
    exact h
  · right
    apply Additive.toMul.injective
    funext v
    rw [unique v]
    change c.toMul w = Global.component w.val fs[frame.slots w] (2 >>> (2*(frame.slots w).val))
    rw [show (2 : ℕ) >>> (2*(frame.slots w).val) = 2 by rw [hw,mul_zero,Nat.shiftRight_zero]]
    exact h

theorem GoodUnits.toInert {V : Concrete} {Kum : KummerTheorem} {C : Charts V Kum}
    (U : GoodUnits C) : UnitAtInert C := by
  intro t nt v q fs eq frame h1 _ ht x
  let c := (C.jac t nt).ev v (Ambient.connectLocal (Ambient.left t) (Ambient.place v.val) x)
  have hp := v.val.property.resolve_left (show v.val.val ≠ 0 by omega)
  have good := monic_good .J t hp (by
    rw [← Int.natAbs_dvd_natAbs] at ht
    rw [Int.natAbs_natCast,Int.natAbs_mul] at ht
    exact ht)
  have H := decode_unit frame h1 (Additive.ofMul (show Fibre .J (q+1) from eq ▸ c.toMul))
    (U t nt v q eq hp good.1 good.2 x)
  have castback {i j : ℕ} (e : i = j) (x : Additive (Fibre .J i)) (y : Additive (Fibre .J j))
      (he : Additive.ofMul (show Fibre .J j from e ▸ x.toMul) = 0 ∨
        Additive.ofMul (show Fibre .J j from e ▸ x.toMul) = y) :
      x = 0 ∨ x = (e.symm ▸ y) := by subst j; exact he
  exact castback eq c _ H

end
#print axioms GoodUnits.toInert
#print axioms unit_bit
end Seven.Tower.Curves
