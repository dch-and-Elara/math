import Tower.Kummer
import Tower.PrimeTheorem

namespace Seven.Tower.Diagonal
noncomputable section
variable {A B C P : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup P]

lemma bounded [Fintype A] (primary : ∀ x : A, ∃ k : ℕ, (2^k:ℕ) • x = 0) :
    ∃ k : ℕ, ∀ x : A, (2^k:ℕ) • x = 0 := by
  choose n hn using primary
  refine ⟨Finset.univ.sup n,fun x => ?_⟩
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f:=n) (Finset.mem_univ x))
  rw [e,add_comm,pow_add,mul_smul,hn,smul_zero]

/-- The only parity obstruction needed at the two-prime step.
If a nonzero element has maximal 2-power order, a dual element gives
a second, different, element at the top doubling level. -/
theorem not_two [Fintype A] (primary : ∀ x : A, ∃ k : ℕ, (2^k:ℕ) • x = 0)
    (pair : A →+ A →+ P) (alt : ∀ x, pair x x = 0)
    (perfect : ∀ x, x ≠ 0 → ∃ y, pair x y ≠ 0) :
    Nat.card (Two A) ≠ 2 := by
  classical
  intro htwo
  let _ := Fintype.ofFinite (Two A)
  rw [Nat.card_eq_fintype_card] at htwo
  have eb := bounded primary
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find eb ≠ 0 from by
    intro hz
    have small : Fintype.card (Two A) ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro x y
      have hall := Nat.find_spec eb
      rw [hz] at hall
      exact Subtype.ext (by simpa using (hall x.val).trans (hall y.val).symm)
    omega)
  have all := Nat.find_spec eb
  rw [hn] at all
  have fail : ¬ ∀ x : A, (2^n:ℕ) • x = 0 := Nat.find_min eb (by omega)
  push Not at fail
  obtain ⟨x,hx⟩ := fail
  obtain ⟨y,hy⟩ := perfect _ hx
  have hy' : pair x ((2^n:ℕ) • y) ≠ 0 := by
    rw [map_nsmul]
    rw [map_nsmul,AddMonoidHom.smul_apply] at hy
    exact hy
  let top (z : A) : Two A := ⟨(2^n:ℕ) • z,by rw [← mul_smul,← pow_succ']; exact all z⟩
  let zero : Two A := ⟨0,by simp⟩
  have hx0 : top x ≠ zero := fun h => hx (congrArg Subtype.val h)
  have hy0 : top y ≠ zero := by
    intro e
    have e' : (2^n:ℕ) • y = 0 := congrArg Subtype.val e
    exact hy' (by rw [e',map_zero])
  have hxy : top x ≠ top y := by
    intro e
    have e' : (2^n:ℕ) • x = (2^n:ℕ) • y := congrArg Subtype.val e
    exact hy' (by rw [← e',map_nsmul,alt,smul_zero])
  have lt : ({top x,top y,zero} : Finset (Two A)).card ≤ Fintype.card (Two A) :=
    Finset.card_le_univ _
  simp [hx0,hy0,hxy,htwo] at lt

#print axioms not_two
end
end Seven.Tower.Diagonal
