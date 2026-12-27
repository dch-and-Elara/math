import Tower.KummerMap
import Tower.TopComparison

namespace Seven.Tower.Jacobian.Quartic
open Seven.Descent Seven.Descent.Global Seven.Tower.Norm Seven.Tower.RationalSites
open Seven.Tower.Primes.Data Seven.Tower.Ambient
noncomputable section

variable {F : Primes.Data} {m : ℕ} (Q : Quartic F m)
  {d : ℚ} {a : Seven.Characters.Cube (m+2)} {r : Run}
  (avoid : ¬ F.good 85121) (hd : d = F.twist a)
  (D : KummerDiagram (loc (twisted_compatible d)) (forgetTwo (left d)) r)

/-- Base change of the étale coordinate of the branch module. Only a
homomorphism sending the distinguished quartic root to the corresponding
root is used, and no compatibility of Sha classes is needed here. -/
def RootMap : Prop :=
  ∀ f : K r.side →+* Etop F m,
    f (Global.theta r.side) = F.alpha (m+2) (modelPoint originalEmbedding) →
  ∀ x : Ambient.H (left d), Q.e (raiseH avoid hd x) =
    Additive.ofMul (sqMap f (toClass D.descent x))

theorem natural_of_root (h : Q.RootMap avoid hd D) : Q.Natural avoid hd D := by
  intro u hu he f hf x
  have e : f (r.twist : K r.side) = (algebraMap (F.K (m+2)) (Etop F m) u)^2 := by
    rw [← map_pow,he,map_intCast,map_intCast,map_intCast]
  rw [map_mul,e] at hf
  have nz : (algebraMap (F.K (m+2)) (Etop F m) u)^2 ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero _).mpr hu)
  have eq := h f (mul_left_cancel₀ nz hf) x
  rw [← forget_raiseH,← eq]
  change _ = forgetTwo _ (Q.e.symm _)
  rw [Q.e.symm_apply_apply]

end
#print axioms natural_of_root
end Seven.Tower.Jacobian.Quartic
