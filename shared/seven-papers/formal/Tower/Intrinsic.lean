import Tower.ProperRestriction
import Tower.ActualPoints
import Tower.JacobianTower

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section

def multipleEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A ≃+ B) (k : ℕ) :
    (nsmulAddMonoidHom (α := A) k).range ≃+ (nsmulAddMonoidHom (α := B) k).range := by
  let a := (nsmulAddMonoidHom (α := A) k).range
  have h : a.map f.toAddMonoidHom = (nsmulAddMonoidHom (α := B) k).range := by
    ext b
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨f x,(map_nsmul f k x).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := f.surjective y
      exact ⟨k • x,⟨x,rfl⟩,map_nsmul f k x⟩
  exact (f.addSubgroupMap a).trans (AddEquiv.addSubgroupCongr h)

variable (F : Primes.Data) (avoid : ¬ F.good 85121) (m : ℕ)

abbrev Sha2 (n : ℕ) := (coords F n avoid).onField.Classes

theorem intrinsic (result : Outcome F (J F) geometric (signature F (m+2))) :
    Module.finrank ℚ (F.K (m+2)) = 2^(m+2) ∧
    Module.rank ℤ ↥(rationalOver (F.K (m+2))) = 0 ∧
    Nat.card (Sha2 F avoid (m+2)) = 2^((8*(m+2)-6)*2^m+8) ∧
    (∀ t : Sha2 F avoid (m+2), (2^(m+4) : ℕ) • t = 0) ∧
    Nonempty ((nsmulAddMonoidHom (α := Sha2 F avoid (m+2)) (2^(m+3))).range ≃+
      (Height.Bit × Height.Bit)) ∧
    ∃ t : Sha2 F avoid (m+2), addOrderOf t = 2^(m+4) ∧
      t ∉ (coords F (m+2) avoid).properImages := by
  obtain ⟨degree,rank,card,kill,⟨p⟩,x,hx,ho⟩ := result
  let Q := coords F (m+2) avoid
  let e := Q.shapiro
  have rank' := (rationalEquiv F m avoid).toIntLinearEquiv.rank_eq
  refine ⟨degree,rank'.symm.trans rank,(Nat.card_congr e.toEquiv).symm.trans card,?_,
    ⟨(multipleEquiv e (2^(m+3))).symm.trans p⟩,e x,(e.addOrderOf_eq x).trans hx,Q.outside x ho⟩
  intro t
  obtain ⟨y,rfl⟩ := e.surjective t
  exact (map_nsmul e _ _).symm.trans ((congrArg e (kill y)).trans (map_zero e))

end
#print axioms intrinsic
end Seven.Tower.Jacobian
