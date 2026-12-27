import Tower.KummerMap
import Tower.DualTransfer

namespace Seven.Tower.Ambient.Input
open Seven.Tower.Dual Seven.Descent.Global Seven.Tower.Norm
noncomputable section

variable {d : ℚ} (I : Input d)

/-- Comparison on the two-torsion cohomology, before forgetting lifts,
local solubility, or quotienting by the two sets of rational points. -/
structure BranchMap where
  j : H (left d) ≃+ Additive (Sq E)
  b : H (right d) ≃+ Additive (Sq F)
  geom : Signs →+ Signs
  ker : ∀ v, geom v = 0 ↔ sums v = 0
  im : ∀ v, sums (geom v) = 0
  gal : geom i2 = (geom i1).swap
  norm : ∀ c : Bool, (∀ v, geom v = diag (switch c (sums v))) →
      ∀ (t : F) (x : H (right d)), b x = Additive.ofMul (cl t) →
        j (mapH I.dual.g x) = Additive.ofMul (cl (Dual.image c t))

lemma left_inc (x : (left d).Classes) : inc I.j x = incl (left d) x := rfl
lemma right_inc (x : (right d).Classes) : inc I.b x = incl (right d) x := rfl

def BranchMap.maps (M : BranchMap I) : SequenceMap I.j I.b I.dual.g.push where
  j := M.j
  b := M.b
  geom := M.geom
  ker := M.ker
  im := M.im
  gal := M.gal
  natural := by
    intro c hc t a ha
    let x := M.b.symm (Additive.ofMul (cl t))
    have he := M.norm c hc t x (M.b.apply_symm_apply _)
    rw [right_inc] at ha
    change incl (right d) a = forgetTwo (right d) x at ha
    rw [left_inc,incl_natural,ha,← forget_mapH]
    change _ = forgetTwo (left d) (M.j.symm (Additive.ofMul (cl (Dual.image c t))))
    rw [← he,AddEquiv.symm_apply_apply]

end
#print axioms BranchMap.maps
end Seven.Tower.Ambient.Input
