import Tower.NormBase

open NumberField Ideal
open scoped Pointwise
namespace Seven.Tower.Primes.Data
noncomputable section
attribute [local instance] normNumberField normGalois
variable (D : Data)

attribute [local instance] Ideal.Quotient.field in
theorem split_implies_squares (n p : ℕ) (hp : p.Prime) (hf : D.residue n p = 1)
    (i : Fin n) : ∃ a : ℤ, (p:ℤ) ∣ D.intRad i - a^2 := by
  let _ := primeZ_max hp
  obtain ⟨⟨P,hP,hL⟩⟩ := (inferInstance : Nonempty (D.Places n p))
  have hn : primeZ p ≠ ⊥ := by simp [primeZ,hp.ne_zero]
  have hm : P.IsMaximal := hP.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hn P)
  unfold residue at hf
  rw [inertiaDegIn_eq_inertiaDeg (primeZ p) P (Gal(D.K n/ℚ)),
    inertiaDeg_eq_of_isMaximal (primeZ p) P] at hf
  obtain ⟨x,hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf).2
    (Ideal.Quotient.mk P (D.zInt i))
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨a,(D.integer_mem (p:=p) P _).mp ?_⟩
  have he : Ideal.Quotient.mk P (a : 𝓞 (D.K n)) = Ideal.Quotient.mk P (D.zInt i) := hx
  rw [Int.cast_sub,Int.cast_pow,← D.zInt_sq,← Ideal.Quotient.eq_zero_iff_mem,
    map_sub,map_pow,map_pow,he,sub_self]

open scoped Classical in
theorem residue_test (avoid : ¬ D.good 85121) (j k : ℕ) (hk : 2*j ≤ k) :
    D.residue (j+2) (D.seq k) =
      if ∀ i : Fin (j+2), IsSquare (D.intRad i : ZMod (D.seq k)) then 1 else 2 := by
  classical
  have hp := D.prime _ (D.ok k).1
  let _ : NeZero (D.seq k) := ⟨hp.ne_zero⟩
  have iff (i : Fin (j+2)) :
      IsSquare (D.intRad i : ZMod (D.seq k)) ↔ ∃ a : ℤ, (D.seq k:ℤ) ∣ D.intRad i - a^2 := by
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x.val,?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_natCast,
        ZMod.natCast_zmod_val,sub_eq_zero,pow_two,hx]
    · rintro ⟨a,ha⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,sub_eq_zero] at ha
      exact ⟨a,by rw [← pow_two,ha]⟩
  split
  · rename_i h
    obtain ⟨ht,hu⟩ := D.old_units avoid j k hk
    exact D.residue_split _ _ hp ht hu (fun i => (iff i).mp (h i))
  · rename_i h
    exact (D.residue_one_two _ _ hp).resolve_left
      (fun he => h (fun i => (iff i).mpr (D.split_implies_squares _ _ hp he i)))

theorem seed_places (avoid : ¬ D.good 85121) (p : ℕ) (hs : p = 797 ∨ p = 1181) :
    D.residue 2 p = 2 ∧ Nat.card (D.Places 2 p) = 2 := by
  have hp : Nat.Prime p := by rcases hs with rfl|rfl <;> norm_num
  have he : ¬ IsSquare (-79 : ZMod p) := by
    have ht : (-79 : ZMod p)^((p-1)/2) ≠ 1 := by
      rcases hs with rfl|rfl <;> decide +kernel
    rintro ⟨x,hx⟩
    have hx0 : x ≠ 0 := by
      intro h
      rw [h,zero_mul] at hx
      revert hx
      rcases hs with rfl|rfl <;> decide
    let _ : Fact p.Prime := ⟨hp⟩
    apply ht
    rw [hx,← pow_two,← pow_mul,show 2*((p-1)/2) = p-1 by omega,
      ZMod.pow_card_sub_one_eq_one hx0]
  obtain ⟨k,rfl⟩ : ∃ k, D.seq k = p := by
    rcases hs with rfl|rfl
    · exact ⟨0,D.zero⟩
    · exact ⟨1,D.one⟩
  have hf : D.residue 2 (D.seq k) = 2 := by
    rw [D.residue_test avoid 0 k (by omega),ite_eq_right]
    intro h
    apply he
    have hb := h 0
    change IsSquare ((-79 : ℤ) : ZMod (D.seq k)) at hb
    simpa using hb
  exact ⟨hf,by simpa [hf] using (D.at_new avoid 0 k (by omega)).2.2⟩

end
#print axioms residue_test
#print axioms seed_places
end Seven.Tower.Primes.Data
