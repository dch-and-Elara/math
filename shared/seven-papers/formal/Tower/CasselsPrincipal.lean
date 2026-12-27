import Tower.NormCurveStep
import Tower.CasselsKernel

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.Primes Primes.Data
noncomputable section
attribute [local instance] normNumberField

variable {D : Data} {n : ℕ}

theorem actual_law (d : ℚ) (g h : D.Gamma n) (x : Pic L) :
    (actual D n d).act (g*h) x = (actual D n d).act g ((actual D n d).act h x) := by
  let act := fun t : Absolute => send t.toRingEquiv.toRingHom
  let χ := RationalSites.character d
  have hm : χ (g.val*h.val) = (χ g.val ^^ χ h.val) :=
    RationalSites.character_mul d g.val h.val
  have ha : ∀ y, act (g.val*h.val) y = act g.val (act h.val y) := by
    intro y
    exact (comp h.val.toRingEquiv.toRingHom g.val.toRingEquiv.toRingHom y).symm
  change Coeff.signedAct act χ (g.val*h.val) x =
    Coeff.signedAct act χ g.val (Coeff.signedAct act χ h.val x)
  unfold Coeff.signedAct
  rw [hm]
  cases eg : χ g.val <;> cases eh : χ h.val <;> simp [ha,map_neg]

theorem principal (d : ℚ)
    (disc : ∀ a : Pic L, IsLocallyConstant fun g : D.Gamma n => (actual D n d).act g a) :
    (actual D n d).resolution.Principal := by
  let C := actual D n d
  intro x
  change C.M at x
  have h : C.boundary x ∈ C.cycles := by
    refine ⟨(disc x).sub (IsLocallyConstant.const x),?_,?_,0,?_⟩
    · intro g h
      change C.act (g*h) x - x = C.act g x - x + C.act g (C.act h x - x)
      have he : C.act (g*h) x = C.act g (C.act h x) := actual_law d g h x
      rw [map_sub,he]
      abel
    · intro v
      refine ⟨C.embed v x,?_⟩
      intro g
      change C.embed v (C.act (placeRestrict D n v g) x - x) = _
      rw [map_sub]
      exact congrArg (fun t => t - C.embed v x) (actual_equivariant D n d v g x)
    · rw [pow_zero,one_smul]
      exact ⟨x,rfl⟩
  exact ⟨⟨_,h⟩,sub_self _⟩

end
#print axioms principal
end Seven.Tower.Jacobian
