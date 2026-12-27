import Tower.Dihedral

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes.Data Seven.Descent.FirstPair
noncomputable section

local notation "d" => Seven.Descent.FirstPair.radical
local notation "incl" => algebraMap S K

lemma base_coord (x : S) : incl x = algebraMap ℚ K x.re + algebraMap ℚ K x.im * d := by
  rw [IsScalarTower.algebraMap_apply ℚ S K, IsScalarTower.algebraMap_apply ℚ S K]
  ext <;> simp [Seven.Descent.FirstPair.radical,← QuadraticAlgebra.C_eq_algebraMap]

lemma full_coord (x : K) : x = incl x.re + incl x.im * root := by
  ext <;> simp [root,← QuadraticAlgebra.C_eq_algebraMap]

lemma star_coord (x : K) : star x = incl x.re + incl x.im * (1-root) := by
  rw [show 1-root = (⟨1,-1⟩ : K) by decide +kernel]
  apply QuadraticAlgebra.ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap]

lemma star_base (x : S) :
    incl (star x) = algebraMap ℚ K x.re - algebraMap ℚ K x.im * d := by
  rw [base_coord]
  simp [sub_eq_add_neg]

variable (ι : K →ₐ[ℚ] L) (σ : Aut)
lemma base_flip (flip : σ (ι d) = -ι d) (x : S) :
    σ (ι (incl x)) = ι (incl (star x)) := by
  rw [base_coord,star_base]
  simp [flip,sub_eq_add_neg]

lemma swap (τ : Aut) (ht : ∀ x : K, τ (ι x) = ι x)
    (move : τ (σ (ι root)) = 1 - σ (ι root)) (flip : σ (ι d) = -ι d) (x : K) :
    τ (σ (ι x)) = σ (ι (star x)) := by
  conv => lhs; rw [full_coord x]
  rw [star_coord]
  simp only [map_add,map_sub,map_mul,map_one,base_flip ι σ flip,move,ht]

lemma four_norm (flip : σ (ι d) = -ι d) (x : K) (p : ℕ)
    (norm : Algebra.norm ℚ x = (p:ℚ)^2) :
    ι x * ι (star x) * (σ (ι x) * σ (ι (star x))) = (p:L)^2 := by
  rw [norm_formula] at norm
  rw [← map_mul σ,← map_mul ι,← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      base_flip ι σ flip,← map_mul ι,← map_mul incl,← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      norm,← IsScalarTower.algebraMap_apply]
  simp

lemma orbit (flip : σ (ι d) = -ι d) (g : Aut) (x : K) :
    g (ι x) = ι x ∨ g (ι x) = ι (star x) ∨ g (ι x) = σ (ι x) ∨
    g (ι x) = σ (ι (star x)) := by
  have hs : (g (ι d))^2 = (ι d)^2 := by rw [← map_pow,← map_pow,radical_sq,map_ofNat,map_ofNat]
  have hr : g (ι root)^2 = g (ι root) + 2*g (ι d) - 3 := by
    rw [← map_pow,← map_pow,root_sq]
    simp only [map_add,map_sub,map_ofNat,map_mul]
  have compare (f : Aut) (same : g (ι d) = f (ι d)) :
      g (ι x) = f (ι x) ∨ g (ι x) = f (ι (star x)) := by
    have he : f (ι root)^2 = f (ι root) + 2*f (ι d) - 3 := by
      rw [← map_pow,← map_pow,root_sq]
      simp only [map_add,map_sub,map_ofNat,map_mul]
    rw [same] at hr
    have zero : (g (ι root)-f (ι root)) * (g (ι root)-(1-f (ι root))) = 0 := by
      linear_combination hr - he
    have hb (a : S) : g (ι (incl a)) = f (ι (incl a)) := by rw [base_coord]; simp [same]
    rcases mul_eq_zero.mp zero with h|h
    · left
      rw [full_coord x]
      simp only [map_add,map_mul,hb,sub_eq_zero.mp h]
    · right
      conv => lhs; rw [full_coord x]
      rw [star_coord]
      simp only [map_add,map_mul,map_sub,map_one,hb,sub_eq_zero.mp h]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with e|e
  · rcases compare 1 e with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (compare σ (e.trans flip.symm)))

#print axioms orbit
end
end Seven.Tower.SignAction
