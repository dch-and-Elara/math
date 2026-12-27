import Tower.NeighborLifts
import Tower.SeedCurves
import Tower.PairingAssembly

namespace Seven.Tower
open Seven.Descent Seven.Descent.Global Seven.Tower.Pairing Seven.Tower.Primes
open Seven.Tower.Ambient Seven.Tower.RationalSites
noncomputable section

theorem Dual.point_zero {A : Type} [AddCommGroup A] {r : ℕ} (N : RationalExact A r)
    (e : N.H ≃+ Additive (Sq Dual.E)) (x : N.M) (d : ℚ)
    (h : e (N.i x) = Additive.ofMul (cl (Dual.point d))) :
    Dual.push N e (Additive.ofMul (cl (Dual.point d))) = 0 := by
  change N.δ (e.symm _) = 0
  rw [← h,e.symm_apply_apply]
  apply AddMonoidHom.mem_ker.mp
  rw [← N.ex]
  exact ⟨x,rfl⟩

/-- The local comparison uses the Brauer class at each place, rather than a
value for the global pairing or its nondegeneracy on a selected span. -/
def Pairing.Matches {s : PairSeed} (C : s.Charts) (B : RelativeBrauer)
    (z : QmodZ) : Prop :=
  ∃ localClass : ∀ v, B.Br v,
    z = ∑ᶠ v, B.invariant v (localClass v) ∧
    (∀ i, ∃ (hd : (C.row i).radicand ≠ 0) (hc : (C.row i).parameter ≠ 0),
      localClass (C.row i).place = B.symbol (C.row i) hd hc) ∧
    ∀ v ∉ Set.range s.chartPlace, localClass v = 0

namespace Curves.Old

variable {D : Data} {u v : Bool} (R : Old D u v) (huv : (u || v) = true)

def bChart (h : (u || v) = true) :
    DescentMaps R.I.b.loc R.I.b.δ (Dual.run (Dual.initial u v)) :=
  Dual.old_eq u v h ▸ R.Bmap.descent

abbrev fromJ (D : Data) (u v : Bool) := (left (scalar D u v)).Classes
abbrev fromB (D : Data) (u v : Bool) := (right (scalar D u v)).Classes

structure Compatibility (huv : (u || v) = true) where
  M : Dual.SequenceMap R.I.j R.I.b R.I.dual.g.push
  branch : ∃ x, M.j (R.I.j.i x) = Additive.ofMul (cl (Dual.point (-scalar D u v)))
  chart : ∀ z, (M.b z).toMul = toClass (R.bChart huv) z
  q : fromJ D u v →+ fromJ D u v →+ QmodZ
  p : fromB D u v →+ fromB D u v →+ QmodZ
  sep : Finite (fromJ D u v) → ∀ x, (∀ y, q x y = 0) → x = 0
  alt : ∀ x, p x x = 0
  adj : ∀ y x, p y (R.I.dual.f.push x) = q (R.I.dual.g.push y) x

variable {R huv}
def Compatibility.LocalFormula (K : R.Compatibility huv) : Prop :=
  let s := Dual.initial u v
  ∀ x y, Dual.marked R.I.b K.M.b s.left x → Dual.marked R.I.b K.M.b s.right y →
    ∃ (C : s.Charts) (B : RelativeBrauer), Matches C B (K.p x y)

theorem Compatibility.cross (K : R.Compatibility huv) (h : K.LocalFormula) : R.CrossData := by
  let s := Dual.initial u v
  have hs : s.twist = scalar D u v :=
    (Dual.twist u v huv).1.trans (seed_eq D u v).1.symm
  obtain ⟨x,y,hx,hy⟩ := Dual.both R.I.b (R.bChart huv) K.M.b K.chart
  obtain ⟨C,B,f,formula,matched,outside⟩ := h x y hx hy
  let Z := cross_from_local_classes C B f K.p K.alt x y hx.1 hy.1 formula matched outside
  refine ⟨K.M,QmodZ,inferInstance,Z,K.q,?_,hx.2,hy.2,K.sep,K.adj⟩
  obtain ⟨w,hw⟩ := K.branch
  exact Dual.point_zero R.I.j K.M.j w (-s.twist) (by rw [hs]; exact hw)

end Curves.Old
end
#print axioms Curves.Old.Compatibility.cross
end Seven.Tower
