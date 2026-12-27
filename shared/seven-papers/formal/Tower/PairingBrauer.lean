import Tower.PairingTotals

namespace Seven.Tower.Pairing
noncomputable section

theorem eq_zero_or_half_of_two_nsmul {x : QmodZ} (hx : (2:ℕ) • x = 0) :
    x = 0 ∨ x = halfInvariant := by
  letI : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  obtain ⟨r,hr,rfl⟩ := AddCircle.eq_coe_Ico x
  rw [← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n,hn⟩ := hx
  have nr : (n : ℚ) = 2*r := by simpa [nsmul_eq_mul,zsmul_eq_mul] using hn
  have hn0 : 0 ≤ n := by exact_mod_cast (show (0:ℚ) ≤ n by linarith [hr.1])
  have hn2 : n < 2 := by exact_mod_cast (show (n:ℚ) < 2 by linarith [hr.2])
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl|rfl
  · left
    rw [show r = 0 by norm_num at nr; linarith]
    rfl
  · right
    rw [show r = 1/2 by norm_num at nr; linarith]
    rfl

/-- After identifying the relative Brauer group with the norm quotient,
the injective local invariant must give exactly the numerical invariant
computed by the norm test. This includes real nonsplit characters. -/
theorem cyclicInvariant_eq_of_injective {K : Type*} [Field K] (d : K) (c : Kˣ)
    (inv : Additive (Kˣ ⧸ normSubgroup d) →+ QmodZ) (hinv : Function.Injective inv) :
    inv (Additive.ofMul (normClass d c)) = cyclicInvariant d (c : K) := by
  let a := Additive.ofMul (normClass d c)
  have h2 : (2:ℕ) • a = 0 := normClass_square d c
  by_cases hc : QNorm d (c : K)
  · rw [inv_zero hc,(normClass_one_iff d c).mpr hc]
    exact inv.map_zero
  have hn : inv a ≠ 0 := fun h => hc ((normClass_one_iff d c).mp (hinv (h.trans inv.map_zero.symm)))
  have htwo : (2:ℕ) • inv a = 0 := by rw [← map_nsmul,h2,map_zero]
  rw [inv_half hc]
  exact (eq_zero_or_half_of_two_nsmul htwo).resolve_left hn

#print axioms cyclicInvariant_eq_of_injective
end
end Seven.Tower.Pairing
