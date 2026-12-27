import Tower.CasselsIsogeny
import Tower.CasselsSupport
import Tower.BranchTower
import Tower.CurveSteps

open NumberField
namespace Seven.Tower.Curves
open Seven.Tower.Jacobian Seven.Tower.Primes Seven.Tower.Primes.Data Seven.Tower.Norm
noncomputable section
attribute [local instance] normNumberField

def transportModel {A B : Type} [AddCommGroup A] [AddCommGroup B] {D : Data}
    {m : ℕ} {z : L} {d : D.K m} (P : PointModel D m z d B) (e : A ≃+ B) :
    PointModel D m z d A where
  W := e.symm P.W
  twice := by rw [← map_add,P.twice,map_zero]
  divisor x := P.divisor (e x)
  monic x h := P.monic _ (by rw [← map_add,h,map_zero])
  divides x h := P.divides _ (by rw [← map_add,h,map_zero])
  unique x y hx hy h := e.injective (P.unique _ _
    (by rw [← map_add,hx,map_zero]) (by rw [← map_add,hy,map_zero]) h)
  empty := by rw [map_zero,P.empty]
  branch := by rw [AddEquiv.apply_symm_apply,P.branch]
  κ := P.κ.comp e.toAddMonoidHom
  evaluation := by simpa using P.evaluation

variable (D : Data) (n : ℕ) (d : ℚ)
abbrev coeff := actual D n d
abbrev N := (coeff D n d).forward (D.stepSign n)
abbrev R := (coeff D n d).backward (D.stepSign n)
abbrev pts := ((coeff D n d).global (D.stepSign n)).q
abbrev locs : SitesOf (D.K n) → Local := (coeff D n d).completion (D.stepSign n)

/-- The global isogeny formula in the kernel-valued Selmer groups of
the trace/anti-trace map and its dual, using all places. -/
structure CasselsLaw : Prop where
  volumes : VolumeLaw (locs D n d)
  finN : Finite (N D n d).KernelSel
  finR : Finite (R D n d).KernelSel
  ratio : total (locs D n d) * (Nat.card (R D n d).KernelSel : ℝ) *
      Nat.card (pts D n d).N.ker =
    (Nat.card (N D n d).KernelSel : ℝ) * Nat.card (pts D n d).R.ker

variable {D n d}
theorem CasselsLaw.stage (L : CasselsLaw D n d)
    (b : Branch D (n+1) (pts D n d))
    (en : (N D n d).KernelSel ≃+ (N D n d).Sel)
    (er : (R D n d).KernelSel ≃+ (R D n d).Sel)
    (pairing : Finite (coeff D n d).Classes →
      Finite ((coeff D n d).twist (D.stepSign n)).Classes →
      Finite ((coeff D n d).induced (D.stepSign n)).Classes →
      Pairings ((coeff D n d).quadratic (D.stepSign n)))
    (T : Finset (FinitePlace (D.K n))) :
    ∃ S : Stage D n d, T ⊆ S.H.support.finite := by
  obtain ⟨V,f,W,h,vol,e⟩ := Support.formula _ L.volumes T
  let _ := L.finN
  let _ := L.finR
  let A : ActualArithmetic D n d V := {
    branch := b
    finN := Finite.of_equiv _ en.toEquiv
    finR := Finite.of_equiv _ er.toEquiv
    pairing := pairing
    support := W
    site := W.place
    volume := vol
    torsion := fun i => L.volumes.torsion (W.place i) }
  have form := L.ratio
  rw [← e,Nat.card_congr en.toEquiv,Nat.card_congr er.toEquiv] at form
  exact ⟨⟨V,A,fun _ => rfl,form⟩,h⟩

end
#print axioms transportModel
#print axioms CasselsLaw.stage
end Seven.Tower.Curves
