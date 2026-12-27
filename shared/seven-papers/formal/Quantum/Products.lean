import Quantum.Theta
import Quantum.Perp
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Matrix

namespace Quantum

open scoped ComplexConjugate
set_option linter.unusedSectionVars false

variable {I J L : Type} [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

def simpleProduct (e : L ≃ I × J) (A : Sq I) (B : Sq J) : Sq L :=
  fun i j => A (e i).1 (e j).1 * B (e i).2 (e j).2

/-- The ordinary binary tensor product in product-basis coordinates e. -/
def productGraph (e : L ≃ I × J) (S : Submodule ℂ (Sq I)) (T : Submodule ℂ (Sq J)) :
    Submodule ℂ (Sq L) :=
  Submodule.span ℂ (Set.range fun p : S × T => simpleProduct e p.1 p.2)

theorem operatorSystem_power {S : Submodule ℂ (Sq I)} (hS : OperatorSystem S) :
    OperatorSystem (power (κ := J) S) := by
  refine ⟨?_, ?_⟩
  · rw [← tensor_one (ι := I) (κ := J)]
    exact Submodule.subset_span ⟨fun _ => ⟨1,hS.1⟩,rfl⟩
  · intro A hA
    induction hA using Submodule.span_induction with
    | mem X hx =>
      obtain ⟨B,rfl⟩ := hx
      rw [tensor_adjoint]
      exact Submodule.subset_span ⟨fun j => ⟨(B j : Sq I)ᴴ,hS.2 _ (B j).property⟩,rfl⟩
    | zero => simp
    | add A B _ _ ha hb => simpa using (power (κ := J) S).add_mem ha hb
    | smul c A _ ha =>
      rw [conjTranspose_smul]
      exact (power (κ := J) S).smul_mem _ ha

def headTail (I : Type) (n : ℕ) : (Fin (n+1) → I) ≃ I × (Fin n → I) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by ext <;> rfl

theorem power_succ (S : Submodule ℂ (Sq I)) (n : ℕ) :
    power (κ := Fin (n+1)) S = productGraph (headTail I n) S (power (κ := Fin n) S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨A,rfl⟩
    let B : power (κ := Fin n) S := ⟨tensor (fun k => (A k.succ : Sq I)),
      Submodule.subset_span ⟨fun k => A k.succ,rfl⟩⟩
    apply Submodule.subset_span
    refine ⟨(A 0,B), ?_⟩
    ext i j
    exact (Fin.prod_univ_succ fun k => (A k : Sq I) (i k) (j k)).symm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨A,⟨B,hB⟩⟩,rfl⟩
    change simpleProduct (headTail I n) (A : Sq I) B ∈ power (κ := Fin (n+1)) S
    induction hB using Submodule.span_induction with
    | mem B hb =>
      obtain ⟨D,rfl⟩ := hb
      apply Submodule.subset_span
      refine ⟨Fin.cases A D, ?_⟩
      ext i j
      exact Fin.prod_univ_succ fun k => ((Fin.cases A D k : S) : Sq I) (i k) (j k)
    | zero =>
      have he : simpleProduct (headTail I n) (A : Sq I) 0 = 0 := by
        ext; simp [simpleProduct]
      rw [he]
      exact Submodule.zero_mem _
    | add B D _ _ hb hd =>
      have he : simpleProduct (headTail I n) (A : Sq I) (B + D) =
          simpleProduct (headTail I n) (A : Sq I) B + simpleProduct (headTail I n) (A : Sq I) D := by
        ext; simp [simpleProduct, mul_add]
      rw [he]
      exact Submodule.add_mem _ hb hd
    | smul c B _ hb =>
      have he : simpleProduct (headTail I n) (A : Sq I) (c • B) =
          c • simpleProduct (headTail I n) (A : Sq I) B := by
        ext; simp [simpleProduct, mul_left_comm]
      rw [he]
      exact Submodule.smul_mem _ _ hb

theorem power_zero_top (S : Submodule ℂ (Sq I)) : power (κ := Fin 0) S = ⊤ := by
  rw [eq_top_iff]
  intro A _
  let z : Fin 0 → I := Fin.elim0
  have h1 : (1 : Sq (Fin 0 → I)) ∈ power (κ := Fin 0) S := by
    rw [← tensor_one (ι := I) (κ := Fin 0)]
    exact Submodule.subset_span ⟨Fin.elim0, by ext; simp [tensor]⟩
  have he : A = (A z z : ℂ) • (1 : Sq (Fin 0 → I)) := by
    ext i j
    rw [Subsingleton.elim i z, Subsingleton.elim j z]
    simp
  rw [he]
  exact Submodule.smul_mem _ _ h1

@[simp] theorem perp_top : perp (⊤ : Submodule ℂ (Sq I)) = ⊥ := by
  have h : perp (⊥ : Submodule ℂ (Sq I)) = ⊤ := by ext; simp [hs]
  rw [← h, perp_perp]

theorem theta_power_zero (S : Submodule ℂ (Sq I)) : theta (power (κ := Fin 0) S) = 1 := by
  have he : thetaValues (power (κ := Fin 0) S) = {1} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · refine ⟨0,0,?_,isHermitian_zero,by simpa using (PosSemidef.one :
        (1 : Sq (Fin 1 × (Fin 0 → I))).PosSemidef), by simp⟩
      intro a b
      exact (perp _).zero_mem
    · rintro r ⟨h,T,hT,_,_,rfl⟩
      have hz : T = 0 := by
        ext ⟨a,i⟩ ⟨b,j⟩
        have hh := hT a b
        rw [power_zero_top, perp_top, Submodule.mem_bot] at hh
        exact congrFun (congrFun hh i) j
      simp [hz]
  rw [theta, he, csSup_singleton]

end Quantum
