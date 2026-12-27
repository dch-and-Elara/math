import Tower.CurveChecks
import Tower.SignedGlobal

namespace Seven.Tower.Curves.Charts
open Seven.Tower.Primes Seven.Tower.Isogeny Seven.Tower.Ambient
open Seven.Descent Seven.Descent.Global Seven.Tower.Pairing
noncomputable section

variable {V : Concrete} {Kum : KummerTheorem} (C : Charts V Kum)
  (I : Signed.Involutions)

def atTwist (s : PairSeed) : Input s.twist where
  nonzero := s.twist_ne
  dual := V.duality _
  fgJ := C.fgJ _ s.twist_ne
  fgB := C.fgB _ s.twist_ne
  jbits := V.Jbits _ s.twist_ne
  bbits := V.Bbits _ s.twist_ne

abbrev coordinate (V : Concrete) (Kum : KummerTheorem) (s : PairSeed) : Signed.Chart s.twist :=
  (V.rightChart Kum s.twist s.twist_ne).squareclasses

def diagram (s : PairSeed) :
    KummerDiagram (C.atTwist s).b.loc (C.atTwist s).b.δ (Dual.run s) := by
  have nz : (Dual.run s).twist ≠ 0 := by
    intro h
    exact s.twist_ne ((Dual.run_twist s).symm.trans (by rw [h,Int.cast_zero]))
  exact (C.b s.twist s.twist_ne _ (Dual.run_twist s).symm).toEtale.diagram (Dual.run s) nz

def MarkedPair (s : PairSeed) : Prop :=
  ∃ x y, Dual.marked (C.atTwist s).b (coordinate V Kum s) s.left x ∧
    Dual.marked (C.atTwist s).b (coordinate V Kum s) s.right y ∧
    (C.p s.twist s.twist_ne).b x y = halfInvariant

theorem computed (s : PairSeed) (eval : Signed.Evaluation I (coordinate V Kum s))
    (formula : Signed.OnSigns I s (C.p _ s.twist_ne).b) : C.MarkedPair s := by
  obtain ⟨x,y,hx,hy⟩ := Dual.both (C.atTwist s).b (C.diagram s).descent
    (coordinate V Kum s) (fun _ => rfl)
  refine ⟨x,y,hx,hy,?_⟩
  have ha : Signed.At I s _ rfl (coordinate V Kum s) (C.p _ s.twist_ne).b := ⟨eval,formula⟩
  obtain ⟨Q,B,f,h,r,o⟩ := Signed.local_formula I s rfl (C.atTwist s)
    _ _ ha x y hx hy
  exact h.trans (global_sum Q B f r o)

theorem with_twist (s : PairSeed) (eval : Signed.Evaluation I (coordinate V Kum s))
    (formula : Signed.OnSigns I s (C.p _ s.twist_ne).b)
    (d : ℚ) (hd : d ≠ 0) (e : s.twist = d) :
    Signed.At I s d e (V.rightChart Kum d hd).squareclasses (C.p d hd).b := by
  subst d
  exact ⟨eval,formula⟩

theorem rules (eval : ∀ s, Signed.Evaluation I (coordinate V Kum s))
    (formula : ∀ s, Signed.OnSigns I s (C.p _ s.twist_ne).b)
    (D : Data) (u v : Bool) (h : (u || v) = true) :
    Signed.Rules I (C.atSeed D u v).seed h (C.polar D u v) :=
  C.with_twist I (Dual.initial u v) (eval _) (formula _) _ (scalar_ne D u v)
    (Signed.initial_twist D u v h)

end
#print axioms computed
#print axioms rules
end Seven.Tower.Curves.Charts
