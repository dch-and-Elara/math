import Article.Fourier
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace OrthoColor
open Matrix
open scoped Kronecker Matrix
noncomputable section
variable {n d c : ℕ}

def blockMap (d m : ℕ) : Op d →+* Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ where
  toFun A := A ⊗ₖ (1:Op m)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_mul' A B := by rw [←mul_kronecker_mul,mul_one]
  map_add' A B := add_kronecker _ _ _

def repeatMap (d m : ℕ) : Op d →+* Op (d*m) :=
  (reindexAlgEquiv ℂ ℂ finProdFinEquiv).toRingEquiv.toRingHom.comp (blockMap d m)

theorem repeat_herm (m : ℕ) {A : Op d} (h : Aᴴ = A) :
    (repeatMap d m A)ᴴ = repeatMap d m A := by
  let e : Fin d × Fin m ≃ Fin (d*m) := finProdFinEquiv
  change (reindex e e (A ⊗ₖ (1:Op m)))ᴴ = reindex e e (A ⊗ₖ (1:Op m))
  rw [conjTranspose_reindex,conjTranspose_kronecker,h,conjTranspose_one]

def Coloring.amplify (Q : Coloring n d c) (m : ℕ) : Coloring n (d*m) c where
  P a x := repeatMap d m (Q.P a x)
  herm a x := repeat_herm m (Q.herm a x)
  idem a x := by rw [←map_mul,Q.idem]
  cover x := by rw [←map_sum,Q.cover,map_one]
  edge a x y h := by rw [←map_mul,Q.edge a x y h,map_zero]

theorem sufficient (hn : 0 < n) (h : n ∣ d) : Admits n d n := by
  obtain ⟨m,rfl⟩ := h
  let : NeZero n := ⟨hn.ne'⟩
  exact ⟨(Fourier.coloring n).amplify m⟩

#print axioms sufficient
end
end OrthoColor
