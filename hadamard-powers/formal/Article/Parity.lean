import Article.Gram

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

open Matrix

theorem index_trace {P : Matrix I I ℂ} (h : P*P=P) : ∃ n : ℕ,P.trace=n := by
  have k : IsIdempotentElem (Matrix.mulVecLin P) := by
    change Matrix.mulVecLin P ∘ₗ Matrix.mulVecLin P=_
    rw [←Matrix.mulVecLin_mul,h]
  rw [←Matrix.trace_mulVecLin_eq P,((LinearMap.isProj_range_iff_isIdempotentElem _).mpr k).trace]
  exact ⟨_,rfl⟩

theorem block {T : Matrix I I ℂ} {c : ℂ} (z : c≠0)
    (h : T*T=c • T) (a : ∀ i∈R,∀ j,j∉R → T i j=0)
    (m : ∀ i,T i i=q) :
    ∃ d : ℕ,(d:ℂ)*c=R.card*(q:ℂ) := by
  let P : Matrix I I ℂ := .of (fun i j => if i∈R then T i j else 0)
  have p : P*P=c • P := by
    ext i j
    by_cases k : i∈R
    · have g : (P*P) i j=(T*T) i j := by
        rw [Matrix.mul_apply,Matrix.mul_apply]
        refine sum_congr rfl fun l _ => ?_
        by_cases u : l∈R
        · simp [P,k,u]
        simp [P,k,u,a i k l u]
      rw [g,h];simp [P,k]
    simp [Matrix.mul_apply,P,k]
  have r : P.trace=R.card*(q:ℂ) := by
    simp [Matrix.trace,P,m]
  obtain ⟨d,w⟩ := index_trace (P:=c⁻¹ • P) (by
    rw [Matrix.smul_mul,Matrix.mul_smul,p,inv_smul_smul₀ z])
  rw [Matrix.trace_smul,r,smul_eq_mul,←div_eq_inv_mul] at w
  exact ⟨d,((div_eq_iff z).mp w).symm⟩

def slice (K : Mat I) (S : Finset I) : Matrix I S ℂ :=
  .of fun i j => K i j.val

omit [Fintype I] in
theorem slice_entry (a : Cells K) (S : Finset I) (i j : I) :
    (slice K S*(slice K S)ᴴ) i j = ∑ t∈S,quot (K i) (K j) t := by
  rw [Matrix.mul_apply,←sum_attach S]
  apply sum_congr rfl
  intro t _
  rw [Matrix.conjTranspose_apply]
  change K i t.val * conj (K j t.val)=K i t.val/K j t.val
  rw [(a j t.val).star,div_eq_mul_inv]

theorem slice_columns (a : Seed q 2 o K) (b : 2≤q) (S : Finset I) :
    (slice K S)ᴴ * slice K S=(Fintype.card I:ℂ) • (1:Matrix S S ℂ) := by
  have u := columns a.torus a.exact.2 (k:=1) (by omega) (by omega)
  ext i j
  have t := congrArg (fun M : Matrix I I ℂ => M i.val j.val) u
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,
    powers,of_apply,pow_one,Subtype.val_inj,slice] using t

theorem even_rectangle (a : Seed q 2 o K) (b : 2≤q) (n : Fintype.card I=2*q)
    (d : Admissible q o K R S) : Even q := by
  have p := slice_columns a b S
  let W := slice K S
  let c : ℂ := Fintype.card I
  have z : c≠0 := by unfold c;rw [n];positivity
  have t : W * Wᴴ * (W * Wᴴ) = c • (W*Wᴴ) := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc Wᴴ W Wᴴ]
    change W * ((Wᴴ * W) * Wᴴ)=_
    rw [show Wᴴ * W=c • 1 from p,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  have r (i) (u : i∈R) (j) (v : j∉R) : (W*Wᴴ) i j=0 := by
    rw [show (W*Wᴴ) i j=_ from slice_entry a.torus.on S i j]
    simpa only [pow_one] using (d.2 i u j v).vanish (k:=1) (by omega) (by omega)
  have g (i) : (W*Wᴴ) i i=q := by
    rw [show (W*Wᴴ) i i=_ from slice_entry a.torus.on S i i]
    simp [quot,fun j => (a.torus.on i j).nz,d.1.Ssize]
  obtain ⟨l,h⟩ := block z t r g
  unfold c at h
  rw [d.1.Rsize,n,Nat.cast_mul,Nat.cast_ofNat,←mul_assoc] at h
  have t := mul_right_cancel₀ (by positivity : (q:ℂ)≠0) h
  have k : l*2=q := by exact_mod_cast t
  exact ⟨l,by omega⟩

end
end PhasePowers
