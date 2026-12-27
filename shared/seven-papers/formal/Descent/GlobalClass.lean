import Descent.GlobalDiscriminant
import Descent.GlobalPrimesB

namespace Seven.Descent.Global

open NumberField
noncomputable section

open scoped nonZeroDivisors

def support : List ℕ := [2,3,11,19,71,79,797,1181,3617,85121]

def above : (a : Side) → ℕ → List (O a)
  | .J => aboveJ
  | .B => aboveB

theorem packets (a : Side) {p : ℕ} (hp : p ∈ support) : Packet p (above a p) := by
  cases a
  case J =>
    simp only [support,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact J2
    · exact J3
    · exact J11
    · exact J19
    · exact J71
    · exact J79
    · exact J797
    · exact J1181
    · exact J3617
    · exact J85121
  case B =>
    simp only [support,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact B2
    · exact B3
    · exact B11
    · exact B19
    · exact B71
    · exact B79
    · exact B797
    · exact B1181
    · exact B3617
    · exact B85121

theorem rational_prime {p : ℕ} (hp : p ∈ support) : Nat.Prime p := by
  simp only [support,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

variable {a : Side}

theorem maximal {x : O a} (hx : Prime x) : (ideal x).IsMaximal :=
  ((Ideal.span_singleton_prime hx.ne_zero).mpr hx).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hx.ne_zero)

theorem above_iff {p : ℕ} (hp : p ∈ support) (I : Ideal (O a)) :
    I.IsPrime ∧ (p : O a) ∈ I ↔ ∃ x ∈ above a p, I = ideal x := by
  have ha := packets a hp
  constructor
  · rintro ⟨hi,hp'⟩
    have m : (above a p).prod ∈ I :=
      hi.mem_of_pow_mem 4 (I.mem_of_dvd ha.cover hp')
    obtain ⟨x,hx,hm⟩ := (hi.multiset_prod_mem_iff_exists_mem (↑(above a p))).mp m
    exact ⟨x,hx,((maximal (ha.all x hx).1).eq_of_le hi.ne_top
      ((Ideal.span_singleton_le_iff_mem I).mpr hm)).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(maximal (ha.all x hx).1).isPrime,Ideal.mem_span_singleton.mpr (ha.all x hx).2⟩

theorem inert_lower {p : ℕ} [Fact p.Prime] (h : ¬IsSquare (3 : ZMod p))
    {I : Ideal (O a)} (hi : I.IsPrime) (hp : (p : O a) ∈ I) (hn : 0 < Ideal.absNorm I) :
    p^2 ≤ Ideal.absNorm I := by
  let _ : Infinite (O a) := Infinite.of_injective (fun n : ℕ => (n : O a)) Nat.cast_injective
  rw [Ideal.absNorm_eq_natCard] at hn ⊢
  let R := O a ⧸ I
  let _ : Finite R := (Nat.card_pos_iff.mp hn).2
  let f := Ideal.Quotient.mk I
  let _ : Fact (¬IsSquare (3 : ZMod p)) := ⟨h⟩
  have hz : (p : R) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  let _ : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hz
  let _ : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  have hs : f (s a) * f (s a) = (3 : ZMod p) • (1:R) + (0 : ZMod p) • f (s a) := by
    rw [← map_mul,← sq,s_sq]
    simp [Algebra.smul_def,map_ofNat]
  let φ : k p →ₐ[ZMod p] R := QuadraticAlgebra.lift ⟨f (s a),hs⟩
  have hc : Nat.card (k p) = p^2 := by rw [qcard,Nat.card_eq_fintype_card,ZMod.card]
  rw [← hc]
  exact Nat.card_le_card_of_injective φ φ.injective

theorem small_principal (I : Ideal (O a)) (hi : I.IsPrime)
    (hn : 0 < Ideal.absNorm I) (hle : Ideal.absNorm I ≤ 12) : I.IsPrincipal := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hd : Ideal.absNorm I ∣ 2^3*3^2*5*7*11 := by
    generalize Ideal.absNorm I = n at *
    interval_cases n <;> decide
  have hm := I.mem_of_dvd (Nat.cast_dvd_cast (α := O a) hd) (Ideal.absNorm_mem I)
  rw [show ((↑(2^3*3^2*5*7*11 : ℕ)) : O a) = 2^3*3^2*5*7*11 by norm_num] at hm
  have h {p : ℕ} (hp : p ∈ support) (hm : (p : O a) ∈ I) : I.IsPrincipal := by
    obtain ⟨x,_,rfl⟩ := (above_iff hp I).mp ⟨hi,hm⟩
    exact ⟨x,rfl⟩
  rcases hi.mem_or_mem hm with hm|hm
  · rcases hi.mem_or_mem hm with hm|hm
    · rcases hi.mem_or_mem hm with hm|hm
      · rcases hi.mem_or_mem hm with hm|hm
        · exact h (p := 2) (by decide) (hi.mem_of_pow_mem 3 hm)
        · exact h (p := 3) (by decide) (hi.mem_of_pow_mem 2 hm)
      · have := inert_lower (p := 5) (ns _ (by decide +kernel) (by decide +kernel)) hi hm hn
        omega
    · have := inert_lower (p := 7) (ns _ (by decide +kernel) (by decide +kernel)) hi hm hn
      omega
  · exact h (p := 11) (by decide) hm

theorem pid (a : Side) : IsPrincipalIdealRing (O a) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hn
  apply small_principal _ hi (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hb : minkowskiNormBound (K a) < 13 := by
    cases a
    · linarith [bound_J]
    · exact bound_B
  have h : Ideal.absNorm (I : Ideal (O a)) < 13 := by exact_mod_cast hn.trans_lt hb
  omega

theorem class_one (a : Side) : classNumber (K a) = 1 := classNumber_eq_one_iff.mpr (pid a)

#print axioms class_one
#print axioms above_iff

end
end Seven.Descent.Global
