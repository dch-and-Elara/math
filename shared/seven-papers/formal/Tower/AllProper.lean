import Tower.WeilTrace
import Tower.ThreeTransfer

namespace Seven.Tower.Norm.Coeff
open Seven.Characters
noncomputable section
variable {n e : ℕ} {S : Sites} (C : Coeff S) (χ : S.G → Cube n)

def pullChar (π : Cube n →+ Cube e) (a : Cube e) : Cube n :=
  (binaryDualEquiv n).symm ((dotCharacter a).comp π)

lemma pull_line (π : Cube n →+ Cube e) (a : Cube e) :
    C.line (π ∘ χ) a = C.line χ (pullChar π a) := by
  unfold line
  congr 1
  funext g
  unfold bit
  rw [pullChar]
  have h : dotCharacter ((binaryDualEquiv n).symm ((dotCharacter a).comp π)) =
      (dotCharacter a).comp π := (binaryDualEquiv n).apply_symm_apply _
  have hg := DFunLike.congr_fun h (χ g)
  change dot (pullChar π a) (χ g) = dot a (π (χ g)) at hg
  simp only [Function.comp_apply,pullChar] at hg ⊢
  rw [hg]

theorem lower (four : ∀ a (x : (C.line χ a).Classes), (4:ℕ) • x = 0)
    (π : Cube n →+ Cube e) : LowTrace (U := (C.weil (π ∘ χ)).Classes) e := by
  apply (C.components (π ∘ χ)).low
  intro a
  change ∀ x : (C.line (π ∘ χ) a).Classes, (4:ℕ) • x = 0
  rw [C.pull_line χ π a]
  exact four _

def precomp (π : Cube n →+ Cube e) (M : Type) [AddCommGroup M] :
    (Cube e → M) →+ (Cube n → M) where
  toFun x i := x (π i)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma precomp_eqv (π : Cube n →+ Cube e) {M : Type} [AddCommGroup M]
    (f : M →+ M) (g : Cube n) (x : Cube e → M) :
    precomp π M (translate f (π g) x) = translate f g (precomp π M x) := by
  funext i
  change f (x (π i + π g)) = f (x (π (i+g)))
  rw [map_add]

/-- Restriction from the quotient extension on geometric product coordinates. -/
def inflate (π : Cube n →+ Cube e) : (C.weil (π ∘ χ)).Hom (C.weil χ) where
  f := precomp π C.M
  fv v := precomp π (C.L v)
  eqv _ := precomp_eqv _ _ _
  eqv_v _ _ := precomp_eqv _ _ _
  nat v x := by
    funext i
    change C.embed v (x (π i + 0)) = C.embed v (x (π (i+0)))
    rw [add_zero,add_zero]

abbrev Quotients (n : ℕ) := Σ e : Fin n, Cube n →+ Cube e.val
abbrev smaller (i : Quotients n) := (C.weil (i.2 ∘ χ)).Classes

def old : AddSubgroup (C.weil χ).Classes :=
  ⨆ i : Quotients n, (C.inflate χ i.2).push.range

theorem primitive (four : ∀ a (x : (C.line χ a).Classes), (4:ℕ) • x = 0)
    (W : Height.Transfer n (C.weil χ).Classes (twoKer (C.weil χ).Classes)) :
    ∃ t : (C.weil χ).Classes, addOrderOf t = 2^(n+2) ∧ t ∉ C.old χ :=
  Height.proper_images W (U := C.smaller χ) (fun i => (C.inflate χ i.2).push)
    (fun i => i.1.val) (fun i => i.1.isLt) (fun i => (C.lower χ four i.2).bound)

end
#print axioms lower
#print axioms primitive
end Seven.Tower.Norm.Coeff
