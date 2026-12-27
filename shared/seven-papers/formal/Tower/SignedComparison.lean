import Tower.SignedLabels
import Tower.SeedModel

namespace Seven.Tower.Signed
open Seven.Tower.Ambient Seven.Tower.Pairing Seven.Tower.Curves Seven.Tower.Primes
open Seven.Descent Seven.Descent.Global Seven.Mumford
noncomputable section

variable (I : Involutions) (s : PairSeed)

abbrev Pair (d : ℚ) := (right d).Classes →+ (right d).Classes →+ QmodZ
abbrev Chart (d : ℚ) := H (right d) ≃+ Additive (Sq (K .B))

def OnSigns (p : Pair s.twist) : Prop :=
  ∀ hx hy, ∃ (C : s.Charts) (B : RelativeBrauer),
    Matches C B (p (ofSign s false I hx) (ofSign s true I hy))

def At (d : ℚ) (eq : s.twist = d) (e : Chart d) (p : Pair d) : Prop := by
  subst d
  exact Evaluation I e ∧ OnSigns I s p

theorem local_formula {d : ℚ} (eq : s.twist = d) (J : Input d)
    (e : Chart d) (p : Pair d) (H : At I s d eq e p)
    (x y : (right d).Classes) (hx : Dual.marked J.b e s.left x) (hy : Dual.marked J.b e s.right y) :
    ∃ (C : s.Charts) (B : RelativeBrauer), Matches C B (p x y) := by
  subst d
  have h : Evaluation I e ∧ OnSigns I s p := H
  obtain ⟨a,rfl⟩ := recognize s false I J e h.1 x hx
  obtain ⟨b,rfl⟩ := recognize s true I J e h.1 y hy
  exact h.2 a b

variable {D : Data} {u v : Bool} (T : SeedModel D u v)
  (h : (u || v) = true) (P : T.Polarized)

lemma initial_twist (D : Data) (u v : Bool) (h : (u || v) = true) :
    (Dual.initial u v).twist = scalar D u v :=
  (Dual.twist u v h).1.trans (seed_eq D u v).1.symm

def Rules : Prop :=
  At I (Dual.initial u v) (scalar D u v) (initial_twist D u v h) T.b.e P.p.b

theorem from_signs (R : Rules I T h P) : (T.compatibility h P).LocalFormula := by
  intro x y hx hy
  apply local_formula I _ (initial_twist D u v h) T.I P.phi.b P.p.b _ x y hx hy
  rw [P.right_chart]
  exact R

end
#print axioms local_formula
#print axioms from_signs
end Seven.Tower.Signed
