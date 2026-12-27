import Tower.NormCurveStep
import Tower.CurveConsequences

namespace Seven.Tower.Curves
open Seven.Tower.Jacobian Seven.Tower.Norm Seven.Tower.Primes Seven.Descent.Global
noncomputable section
attribute [local instance] Primes.Data.normNumberField

/-- The same comparison of absolute Galois, Weil restriction, and local
completions is used at every height. This input does not contain indices,
orders, ranks or any vanishing of particular classes. -/
structure Comparison (D : Data) where
  sh : ∀ n d, d ≠ 0 → (actual D n d).Classes ≃+ Sh D n d
  shUp : ∀ n d, d ≠ 0 → ((actual D n d).induced (D.stepSign n)).Classes ≃+ Sh D (n+1) d
  pt : ∀ n d, d ≠ 0 → Coeff.fixedPoints (actual D n d).act ≃+ J D n d
  ptUp : ∀ n d, d ≠ 0 →
    Coeff.fixedPoints ((actual D n d).induced (D.stepSign n)).act ≃+ J D (n+1) d

structure Stage (D : Data) (n : ℕ) (d : ℚ) where
  V : Type
  [f : Fintype V]
  H : ActualArithmetic D n d V
  site : ∀ v, H.site v = Sum.map (fun w => w) Subtype.val (H.support.label v)
  formula : H.isogeny_formula

attribute [instance] Stage.f

variable {D : Data} {n : ℕ} {d : ℚ} (S : Stage D n d)
  (E : Comparison D) (avoid : ¬ D.good 85121) (hd : d ≠ 0)

theorem rad_nonzero (D : Data) (n : ℕ) : D.radicand n ≠ 0 := by
  match n with
  | 0 => norm_num [Data.radicand]
  | 1 => norm_num [Data.radicand]
  | j+2 =>
    rw [Data.radicand]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (D.prP j).ne_zero) (Nat.cast_ne_zero.mpr (D.prQ j).ne_zero)

def Stage.link (S : Stage D n d) (E : Comparison D) (avoid : ¬ D.good 85121) (hd : d ≠ 0) :
    Link D n S.V (Sh D n d) (Sh D n (d * D.radicand n)) (Sh D (n+1) d) :=
  let L := actualLink S.H hd avoid S.site S.formula
  { L with
    a := E.sh _ _ hd
    b := L.b.trans (E.sh _ _ (mul_ne_zero hd (rad_nonzero D n)))
    u := E.shUp _ _ hd }

def pointCongr {T : Sites} {C C' : Coeff T} (e : C = C') :
    Coeff.fixedPoints C.act ≃+ Coeff.fixedPoints C'.act := by
  subst C'; exact AddEquiv.refl _

theorem Stage.realizes :
    (S.link E avoid hd).T.pts.Realizes (J D n d) (J D n (d*D.radicand n)) (J D (n+1) d) := by
  refine ⟨⟨E.pt _ _ hd⟩,⟨?_⟩,⟨E.ptUp _ _ hd⟩⟩
  exact (pointCongr (actual_twist D n hd avoid)).trans
    (E.pt _ _ (mul_ne_zero hd (rad_nonzero D n)))

theorem packet_ne (D : Data) (s : Finset ℕ) : packet D s ≠ 0 := by
  rw [← integralPacket_cast]
  exact Nat.cast_ne_zero.mpr (integralPacket_pos D s).ne'

lemma first_ne (s : Finset ℕ) (b : Bool) : firstTwist D s b ≠ 0 := by
  cases b
  · exact packet_ne D s
  · exact mul_ne_zero (packet_ne D s) (show D.radicand 1 ≠ 0 by norm_num [Data.radicand])

end
#print axioms Stage.realizes
end Seven.Tower.Curves
