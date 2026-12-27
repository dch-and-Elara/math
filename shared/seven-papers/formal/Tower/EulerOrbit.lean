import Tower.UnramifiedSigns
import Mathlib.RingTheory.Coprime.Lemmas
namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes.Data
noncomputable section
variable {p q : ℕ} {P : Ideal O} {N : IntermediateField ℚ L} {σ : Aut}

lemma nonzero (hp : p.Prime) (hP : P.IsPrime) (over : (p : O) ∈ P)
    (hq : q.Prime) (ne : q ≠ p) : (q : O) ∉ P := by
  intro h
  obtain ⟨a,b,e⟩ := (Nat.coprime_primes hq hp).mpr ne |>.cast (R := O)
  exact hP.ne_top (P.eq_top_iff_one.mpr (e ▸ P.add_mem (P.mul_mem_left a h) (P.mul_mem_left b over)))

lemma AtPrime.fermat (h : AtPrime N p P σ) (hp : p.Prime) (hq : q.Prime) (ne : q ≠ p) :
    (Ideal.Quotient.mk P (q:O))^(p-1) = 1 := by
  have : P.IsPrime := h.1
  have nz := mt Ideal.Quotient.eq_zero_iff_mem.mp (nonzero hp h.1 h.2.1 hq ne)
  apply mul_right_cancel₀ nz
  rw [← pow_succ,Nat.sub_add_cancel hp.one_le,one_mul]
  exact (h.2.2 (q:O) (q:O) (by simp) (by simp)).symm

lemma euler_act (h : AtPrime N p P σ) (x : O) (hx : x.val ∈ N)
    (hx' : σ x.val ∈ N) (sq : σ (σ x.val) = x.val) :
    euler p P (act σ x) = euler p P x := by
  unfold euler
  apply decide_eq_decide.mpr
  apply not_congr
  have a := h.2.2 x (act σ x) hx rfl
  have b := h.2.2 (act σ x) x hx' sq.symm
  constructor
  · intro he
    rw [b,pow_right_comm,he,one_pow]
  · intro he
    rw [a,pow_right_comm,he,one_pow]

lemma euler_pair (h : AtPrime N p P σ) (hp : p.Prime) (odd : Odd p)
    (hq : q.Prime) (ne : q ≠ p) (x y : O) (hx : x.val ∈ N) (hy : y.val ∈ N)
    (norm : x*y*(act σ x*act σ y) = (q:O)^2) :
    euler p P x = euler p P y := by
  let ρ := Ideal.Quotient.mk P
  have e : ρ x * ρ y * ((ρ x)^p * (ρ y)^p) = (ρ (q:O))^2 := by
    have eq := congrArg (Ideal.Quotient.mk P) norm
    rw [map_mul,map_mul,map_mul,h.2.2 x (act σ x) hx rfl,h.2.2 y (act σ y) hy rfl,map_pow] at eq
    exact eq
  have a : 2*((p-1)/2) = p-1 := by obtain ⟨d,hd⟩ := odd; omega
  have b : (p+1)*((p-1)/2) = (p*p-1)/2 := by
    obtain ⟨d,hd⟩ := odd
    have eq : (p+1)*(p-1)=p*p-1 := by
      rw [show (p+1)*(p-1)=(p-1)*(p+1) from mul_comm _ _]
      rw [show p = (p-1)+1 by omega]
      simp [Nat.mul_add]
      ring_nf
    have hh : 2*((p+1)*((p-1)/2)) = p*p-1 := by rw [mul_left_comm,a,eq]
    omega
  have prod : ρ x ^ ((p*p-1)/2) * ρ y ^ ((p*p-1)/2) = 1 := by
    rw [← mul_pow,← b,pow_mul,pow_succ',mul_pow _ _ p,e,← pow_mul,a]
    exact h.fermat hp hq ne
  unfold euler
  apply decide_eq_decide.mpr
  apply not_congr
  exact ⟨fun e1 => by rw [e1,one_mul] at prod; exact prod,
    fun e1 => by rw [e1,mul_one] at prod; exact prod⟩

#print axioms euler_pair
end
end Seven.Tower.SignAction
