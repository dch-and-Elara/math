import Tower.DetectField
import Tower.NormBranch
import Descent.GlobalSelmer

namespace Seven.Tower.Primes.Data
open Seven.Radicals Seven.Descent.Global Seven.Tower.LocalGlobal
noncomputable section
attribute [local instance] normNumberField

variable {F : Data} {n : ℕ} {z : L} {d : F.K n}
  {A : Type} [AddCommGroup A]

/-- Odd-degree hyperelliptic branch-subset coordinates (the bit at 0
is forced by parity), and evaluation of x-T at the rational branch.
The divisor may be any monic factor at this stage. -/
structure PointModel (F : Data) (n : ℕ) (z : L) (d : F.K n) (A : Type) [AddCommGroup A] where
  W : A
  twice : W + W = 0
  divisor : A → Polynomial (F.K n)
  monic : ∀ x, x+x = 0 → (divisor x).Monic
  divides : ∀ x, x+x = 0 → divisor x ∣ F.branchPoly n
  unique : ∀ x y, x+x = 0 → y+y = 0 → divisor x = divisor y → x = y
  empty : divisor 0 = 1
  branch : divisor W = F.branchPoly n
  κ : A →+ Additive (Sq (F.RootField n z))
  evaluation : (κ W).toMul = cl (F.twistedRoot n z d)

namespace PointModel
variable (P : PointModel F n z d A) (avoid : ¬ F.good 85121)
  (hz : originalModel z = 0) (hd : d ≠ 0)

include avoid in
theorem torsion (x : A) : x+x = 0 ↔ x = 0 ∨ x = P.W := by
  constructor
  · intro hx
    rcases F.divisor_cases avoid n _ (P.monic x hx) (P.divides x hx) with h|h
    · exact .inl (P.unique _ _ hx (zero_add _) (h.trans P.empty.symm))
    · exact .inr (P.unique _ _ hx P.twice (h.trans P.branch.symm))
  · rintro (rfl|rfl)
    · exact zero_add _
    · exact P.twice

theorem double_zero (x : A) : P.κ (x+x) = 0 := by
  rw [map_add]
  exact Additive.toMul.injective (sq_id _)

include avoid hz hd
theorem not_double (x : A) : x+x ≠ P.W := by
  intro h
  have e := P.double_zero x
  rw [h] at e
  exact F.twisted_nonsquare n z avoid hz hd ((cl_eq _).mp
    (P.evaluation.symm.trans (congrArg Additive.toMul e)))

theorem nonzero : P.W ≠ 0 := fun h => P.not_double avoid hz hd 0 ((zero_add _).trans h.symm)

include P in
theorem card : Nat.card (Two A) = 2 := Norm.two_card P.W (P.nonzero avoid hz hd) (P.torsion avoid)

theorem primary_iff (x : A) :
    (∃ k : ℕ, (2^k : ℕ) • x = 0) ↔ x = 0 ∨ x = P.W := by
  refine ⟨?_,fun h => ⟨1,by rw [pow_one,two_smul]; exact (P.torsion avoid x).mpr h⟩⟩
  rintro ⟨k,h⟩
  induction k generalizing x with
  | zero => exact .inl (by simpa using h)
  | succ k ih =>
    rw [pow_succ,mul_smul,two_smul] at h
    exact (P.torsion avoid x).mp ((ih _ h).resolve_right (P.not_double avoid hz hd x))

/-- Finite rank-zero point group. Counting the cokernel of doubling
avoids assuming that all points themselves are two-primary. -/
theorem image [Finite A] (x : A) :
    P.κ x = 0 ∨ P.κ x = P.κ P.W := by
  let B := (nsmulAddMonoidHom (α:=A) 2).range
  have size : Nat.card (A ⧸ B) = 2 := (finite_double A).trans (P.card avoid hz hd)
  let π := QuotientAddGroup.mk' B
  have hw : π P.W ≠ 0 := by
    intro he
    have hm : P.W ∈ B := (QuotientAddGroup.eq_zero_iff _).mp he
    obtain ⟨y,hy⟩ := hm
    exact P.not_double avoid hz hd y (by simpa [two_smul] using hy)
  let f : Bool → A ⧸ B := fun b => if b then π P.W else 0
  have hi : Function.Injective f := by
    intro a b e
    cases a <;> cases b <;> simp_all [f,Ne.symm hw]
  have hs := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,by simp [size]⟩).2
  have hk : B ≤ P.κ.ker := by
    rintro _ ⟨y,rfl⟩
    simpa [AddMonoidHom.mem_ker,two_smul] using P.double_zero y
  let g := QuotientAddGroup.lift B P.κ hk
  obtain ⟨b,hb⟩ := hs (π x)
  change g (π x) = 0 ∨ g (π x) = g (π P.W)
  rw [← hb]
  cases b <;> simp [f]
end PointModel

end
#print axioms PointModel.torsion
#print axioms PointModel.primary_iff
#print axioms PointModel.image
end Seven.Tower.Primes.Data