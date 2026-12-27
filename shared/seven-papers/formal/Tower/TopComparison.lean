import Tower.AmbientMaps

namespace Seven.Tower.Jacobian
open Seven.Descent Seven.Descent.Global Seven.Tower.Norm Seven.Tower.RationalSites
open Seven.Tower.Detection Seven.Tower.Primes.Data Seven.Tower.Ambient
noncomputable section

variable {F : Primes.Data} {m : ℕ}
abbrev W (F : Primes.Data) (m : ℕ) := geometric.weil (signature F (m+2))
abbrev Etop (F : Primes.Data) (m : ℕ) := F.At (m+2) originalEmbedding

def ptEq (F : Primes.Data) (m : ℕ) :
    J F (m+2) 1 ≃+ Ambient.Points (W F m) := by
  have h : RationalSites.model F geometric (m+2) 1 = W F m := by
    rw [RationalSites.model,twisted_one]
  exact (show ∀ (C D : Coeff rational), C = D → Ambient.Points C ≃+ Ambient.Points D
    from by rintro C _ rfl; exact AddEquiv.refl _) _ _ h

structure Quartic (F : Primes.Data) (m : ℕ) where
  e : Ambient.H (W F m) ≃+ Additive (Sq (Etop F m))
  pts : PointModel F (m+2) (modelPoint originalEmbedding) 1 (J F (m+2) 1)
  connect : ∀ x, pts.κ x = e (Ambient.connect (W F m) (ptEq F m x))

namespace Quartic
variable (Q : Quartic F m)

def proj : Additive (Sq (Etop F m)) →+ WC (W F m) :=
  (forgetTwo (W F m)).comp Q.e.symm.toAddMonoidHom

lemma exactness : Q.pts.κ.range = Q.proj.ker := by
  ext t
  change (∃ x, Q.pts.κ x = t) ↔ Q.e.symm t ∈ (forgetTwo (W F m)).ker
  rw [← middle]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨ptEq F m x,by rw [Q.connect,Q.e.symm_apply_apply]⟩
  · rintro ⟨x,hx⟩
    exact ⟨(ptEq F m).symm x,by rw [Q.connect,AddEquiv.apply_symm_apply,hx,
      AddEquiv.apply_symm_apply]⟩

def target : Target F (m+2) originalEmbedding (J F (m+2) 1) (top F (m+2)) (WC (W F m)) :=
  ⟨Q.pts,Q.proj,Q.exactness,Ambient.incl _,incl_injective _⟩

variable {d : ℚ} {a : Seven.Characters.Cube (m+2)} {r : Run}
    (avoid : ¬ F.good 85121) (hd : d = F.twist a)
    (D : KummerDiagram (loc (twisted_compatible d)) (forgetTwo (left d)) r)

def Natural : Prop :=
  ∀ u : F.K (m+2), u ≠ 0 →
    u^2 = algebraMap ℚ (F.K (m+2)) (r.twist : ℚ) →
  ∀ f : K r.side →+* Etop F m,
    f ((r.twist : K r.side) * Global.theta r.side) =
      (algebraMap (F.K (m+2)) (Etop F m) u)^2 * F.alpha (m+2) (modelPoint originalEmbedding) →
  ∀ x : Ambient.H (left d), raiseTo avoid hd (forgetTwo (left d) x) =
    Q.proj (Additive.ofMul (sqMap f (toClass D.descent x)))

def leaf (nat : Q.Natural avoid hd D) : Leaf Q.target (parts F (m+2)) a r where
  H := Ambient.H (left d)
  W := WC (left d)
  L p := obstruction (left d) (place p)
  gH := inferInstance
  gW := inferInstance
  gL _ := inferInstance
  loc := loc (twisted_compatible d)
  δ := forgetTwo (left d)
  maps := D.descent
  range2 := Ambient.range _
  ident := (identify (twisted_compatible d)).trans (classCongr (line_eq avoid hd))
  baseChange := raiseTo avoid hd
  compat := raiseTo_restrict avoid hd
  natural := nat

end Quartic
end
#print axioms Quartic.exactness
#print axioms Quartic.leaf
end Seven.Tower.Jacobian
