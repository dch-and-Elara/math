import Tower.NormSplit

open NumberField Ideal
open scoped Pointwise
namespace Seven.Tower.Primes.Data
noncomputable section
attribute [local instance] normNumberField normGalois
variable (D : Data)

theorem old_units (avoid : ¬ D.good 85121) (j k : ℕ) (hk : 2*j ≤ k) :
    (¬ (D.seq k : ℤ) ∣ 2) ∧ ∀ i : Fin (j+2), ¬ (D.seq k : ℤ) ∣ D.intRad i := by
  have h := D.prime _ (D.ok k).1
  have hl : 797 ≤ D.seq k := D.zero ▸ D.increasing.monotone (Nat.zero_le k)
  have ne : D.seq k ≠ 85121 := fun e => avoid (e ▸ (D.ok k).1)
  have nd (q : ℕ) (hq : q.Prime) (hn : D.seq k ≠ q) : ¬ (D.seq k : ℤ) ∣ (q:ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun he => (Nat.dvd_prime hq).mp he |>.elim h.ne_one hn
  refine ⟨by simpa using nd 2 Nat.prime_two (by omega),?_⟩
  have pr := Nat.prime_iff_prime_int.mp h
  rintro ⟨i,hi⟩
  match i with
  | 0 => simpa [intRad] using nd 79 (by norm_num) (by omega)
  | 1 =>
    simp only [intRad,pr.dvd_mul,Int.dvd_neg]
    exact not_or.mpr ⟨by simpa using nd 19 (by norm_num) (by omega),
      by simpa using nd 85121 (by norm_num) ne⟩
  | a+2 =>
    rw [intRad,pr.dvd_mul]
    exact not_or.mpr ⟨nd _ (D.prP a) (D.increasing (show 2*a < k by omega)).ne',
      nd _ (D.prQ a) (D.increasing (show 2*a+1 < k by omega)).ne'⟩

theorem at_new (avoid : ¬ D.good 85121) (j k : ℕ) (hk : 2*j ≤ k) :
    let p := D.seq k
    let f := D.residue (j+2) p
    (primeZ p).ramificationIdxIn (𝓞 (D.K (j+2))) = 1 ∧ (f = 1 ∨ f = 2) ∧
      Nat.card (D.Places (j+2) p) = 2^(j+2) / f := by
  obtain ⟨ht,hu⟩ := D.old_units avoid j k hk
  have hp := D.prime _ (D.ok k).1
  have hf := D.residue_one_two (j+2) _ hp
  refine ⟨D.unramified_units _ _ hp ht hu,hf,?_⟩
  rw [← D.places_count avoid _ _ hp ht hu, Nat.mul_div_cancel _ (by omega)]

theorem base_split (avoid : ¬ D.good 85121) (p : ℕ) (hp : p = 19 ∨ p = 85121) :
    (primeZ p).ramificationIdxIn (𝓞 (D.K 1)) = 1 ∧
    D.residue 1 p = 1 ∧ Nat.card (D.Places 1 p) = 2 := by
  have h : p.Prime := by rcases hp with rfl|rfl <;> norm_num
  have ht : ¬ (p:ℤ) ∣ 2 := by rcases hp with rfl|rfl <;> decide
  have hu : ∀ i : Fin 1, ¬ (p:ℤ) ∣ D.intRad i := by
    intro i; fin_cases i; change ¬ (p:ℤ) ∣ -79; rcases hp with rfl|rfl <;> decide
  have hs : ∀ i : Fin 1, ∃ a : ℤ, (p:ℤ) ∣ D.intRad i - a^2 := by
    intro i; fin_cases i
    change ∃ a : ℤ, (p:ℤ) ∣ -79 - a^2
    rcases hp with rfl|rfl
    · exact ⟨4,by decide⟩
    · exact ⟨2658,by decide⟩
  have he := D.residue_split 1 p h ht hu hs
  refine ⟨D.unramified_units _ _ h ht hu,he,?_⟩
  simpa [he] using D.places_count avoid 1 p h ht hu

end
#print axioms at_new
#print axioms base_split
end Seven.Tower.Primes.Data
