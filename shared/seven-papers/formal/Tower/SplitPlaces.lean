import Tower.Place71

namespace Seven.Tower.Seed
open Polynomial PadicInt
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem splitAt (d a : ℤ) (h : (a^2-d) % p = 0) (hd : (2*a) % p ≠ 0) :
    IsSquare (d : ℚ_[p]) := by
  obtain ⟨w,hw,_⟩ := lift_root (p:=p) (X^2-C d) a (by simpa using h)
    (by simpa [derivative_pow] using hd)
  have he : w^2 = (d : ℤ_[p]) := by simpa [sub_eq_zero] using hw
  exact ⟨w, by rw [← sq, ← PadicInt.coe_pow, he, PadicInt.coe_intCast]⟩

theorem twoSplit (k : ℤ) : IsSquare (((8*k+1:ℤ) : ℚ_[2])) := by
  obtain ⟨w,hw,_⟩ := lift_root (p:=2) (2*X^2+X-C k) (if k%2=0 then 0 else 1)
    (by split <;> simp <;> omega) (by split <;> norm_num [derivative_mul,derivative_pow])
  have he : 2*w^2+w-(k:ℤ_[2]) = 0 := by simpa [map_ofNat] using hw
  have ht : (1+4*w)^2 = ((8*k+1:ℤ):ℤ_[2]) := by push_cast;linear_combination 8*he
  exact ⟨↑(1+4*w),by rw [← sq,← PadicInt.coe_pow,ht,PadicInt.coe_intCast]⟩

lemma inertAt (d : ℤ) (test : ∀ u : ZMod p, u^2 ≠ d) : ¬ IsSquare (d : ℚ_[p]) := by
  have h : ResidueNonSquare (d : ℤ_[p]) 1 := by
    constructor
    · simp
    · intro x e
      apply test (PadicInt.toZMod x)
      simpa using congrArg PadicInt.toZMod e
  simpa only [PadicInt.coe_intCast,Int.cast_one,div_one] using field_nonsquare h

theorem split85121 (hp : p ∈ ([2,5,11,13,17,19,41,79] : List ℕ)) :
    IsSquare (85121 : ℚ_[p]) := by
  have test : p = 2 ∨ ∃ a : ℤ, (a^2-85121) % p = 0 ∧ (2*a) % p ≠ 0 := by
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr ⟨1,by decide⟩
    · exact .inr ⟨5,by decide⟩
    · exact .inr ⟨6,by decide⟩
    · exact .inr ⟨6,by decide⟩
    · exact .inr ⟨1,by decide⟩
    · exact .inr ⟨13,by decide⟩
    · exact .inr ⟨14,by decide⟩
  rcases test with rfl | ⟨a,h,d⟩
  · convert twoSplit 10640 using 1; norm_num
  · simpa using splitAt (p:=p) 85121 a h d

set_option maxHeartbeats 2000000 in
theorem inert85121 (hp : p=3 ∨ p=71) : ¬ IsSquare (85121 : ℚ_[p]) := by
  have test : ∀ u : ZMod p, u^2 ≠ (85121:ℤ) := by
    have h3 : ∀ w : ZMod 3, w^2 ≠ (85121:ℤ) := by intro w; fin_cases w <;> decide
    have h71 : ∀ w : ZMod 71, w^2 ≠ (85121:ℤ) := by intro w; fin_cases w <;> decide
    rcases hp with rfl|rfl
    · exact h3
    · exact h71
  simpa using inertAt (p:=p) 85121 test

theorem splitPair (hp : p ∈ ([2,3,11,71] : List ℕ)) :
    IsSquare (941257 : ℚ_[p]) := by
  have test : p = 2 ∨ ∃ a : ℤ, (a^2-941257) % p = 0 ∧ (2*a) % p ≠ 0 := by
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr ⟨1,by decide⟩
    · exact .inr ⟨3,by decide⟩
    · exact .inr ⟨9,by decide⟩
  rcases test with rfl | ⟨a,h,d⟩
  · convert twoSplit 117657 using 1; norm_num
  · simpa using splitAt (p:=p) 941257 a h d

end
#print axioms split85121
#print axioms inert85121
#print axioms splitPair
end Seven.Tower.Seed
