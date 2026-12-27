import Tower.Chosen
import Mathlib.RingTheory.Henselian

namespace Seven.Tower.SignAction
open Polynomial NumberField Seven.Descent.FirstPair
noncomputable section

/-- An integral root of u²+u=2t gives a square root of 1+8t.
The derivative at the initial root 0 is 1, even in residue characteristic two. -/
lemma hensel_eight {R : Type} [CommRing R] (I : Ideal R) [HenselianRing R I]
    (hI : (2:R) ∈ I) (t : R) : ∃ y : R, 1+8*t = y^2 := by
  let f : R[X] := X^2 + X - C (2*t)
  have h : f.eval 0 ∈ I := by
    simpa [f] using I.neg_mem (I.mul_mem_right t hI)
  have d : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 0)) := by
    simp [f,derivative_X_pow]
  obtain ⟨u,hu,_⟩ := HenselianRing.exists_isRoot h d
  have e : u^2 + u - 2*t = 0 := by simpa [f,IsRoot.def] using hu
  exact ⟨2*u+1,by linear_combination -4*e⟩

/-- These conditions are stated on the generator, not on its squareclass. -/
def RayLocal (V : LocalSymbol) (x y : 𝓞 K) : Prop :=
  (∃ (j : ℝ →+* V.C) (t : ℝ), 0 < t ∧ V.emb x.val = V.emb y.val * j t) ∨
  (∃ (R : Type) (_ : CommRing R) (I : Ideal R) (_ : HenselianRing R I)
      (j : R →+* V.C) (t : R), (2:R) ∈ I ∧ V.emb x.val = V.emb y.val * j (1+8*t))

lemma RayLocal.square {V : LocalSymbol} {x y : 𝓞 K} (h : RayLocal V x y) (hx : x.val ≠ 0) :
    V.same x y := by
  have nz : V.emb x.val ≠ 0 := (map_ne_zero_iff V.emb V.emb.injective).mpr hx
  have goal (w : V.C) (e : V.emb x.val = V.emb y.val * w^2) : V.same x y :=
    ⟨w,fun he => nz (by rw [e,he];simp),e⟩
  rcases h with ⟨j,t,ht,e⟩|⟨R,_,I,_,j,t,hI,e⟩
  · apply goal (j (Real.sqrt t))
    rw [← map_pow,Real.sq_sqrt ht.le,e]
  · obtain ⟨u,hu⟩ := hensel_eight I hI t
    apply goal (j u)
    rw [← map_pow,← hu,e]

#print axioms RayLocal.square
end
end Seven.Tower.SignAction
