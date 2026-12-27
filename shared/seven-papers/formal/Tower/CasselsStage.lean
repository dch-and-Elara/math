import Tower.CasselsRatio
import Tower.CasselsPrincipal
import Tower.CTWeil

open NumberField
namespace Seven.Tower.Curves
open Seven.Tower.Jacobian Seven.Tower.Primes Seven.Tower.Primes.Data Seven.Tower.Norm
noncomputable section
attribute [local instance] normNumberField

/-- The only inputs about the Jacobian itself are geometric divisibility,
continuity of point orbits, odd-degree descent on points, local volumes,
isogeny duality and functoriality of polarized Cassels--Tate pairings. -/
structure Geometry (D : Data) where
  half : ∀ x : Pic L, ∃ a, a+a = x
  disc : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → ∀ a : Pic L,
    IsLocallyConstant fun g : D.Gamma n => (actual D n d).act g a
  branch : ∀ (n : ℕ) (d : ℚ), d ≠ 0 →
    PointModel D n (modelPoint originalEmbedding) (algebraMap ℚ (D.K n) d) (J D n d)
  cassels : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) → CasselsLaw D n d
  product : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) →
    Seven.Tower.CT.QuadraticLaw (actual D n d) (D.stepSign n)

variable {D : Data} (G : Geometry D)

theorem Geometry.stages (G : Geometry D) (E : Comparison D) (avoid : ¬ D.good 85121)
    (n : ℕ) (d : ℚ) (hd : d ≠ 0) (T : Finset (FinitePlace (D.K n))) :
    ∃ S : Stage D n d, T ⊆ S.H.support.finite := by
  have a := D.sign_nontrivial n avoid
  have src := Jacobian.principal d (G.disc n d hd)
  have dst : ((actual D n d).twist (D.stepSign n)).resolution.Principal := by
    rw [actual_twist D n hd avoid]
    exact Jacobian.principal _ (G.disc n _ (mul_ne_zero hd (rad_nonzero D n)))
  obtain ⟨⟨u⟩,⟨v⟩⟩ := (actual D n d).cassels_kernels (D.stepSign n) G.half src dst
  let P := transportModel (G.branch (n+1) d hd) (E.ptUp n d hd)
  obtain ⟨b⟩ := P.toBranch avoid (model_satisfied _) ((map_ne_zero _).mpr hd) (pts D n d)
  exact (G.cassels n d hd a).stage b u v
    (Seven.Tower.CT.QuadraticLaw.pairings _ (G.product n d hd a)) T

end
#print axioms Geometry.stages
end Seven.Tower.Curves
