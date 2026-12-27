import Tower.NormPlaces

open NumberField Ideal
open scoped Pointwise
namespace Seven.Tower.Primes.Data
noncomputable section
attribute [local instance] normNumberField normGalois
variable (D : Data)

theorem fix_unit {n p : ℕ} (ht : ¬ (p:ℤ) ∣ 2)
    (hu : ∀ i : Fin n, ¬ (p:ℤ) ∣ D.intRad i)
    (P : Ideal (𝓞 (D.K n))) [P.LiesOver (primeZ p)] [hP : P.IsPrime]
    (σ : Gal(D.K n/ℚ)) (he : ∀ i : Fin n, σ • D.zInt i - D.zInt i ∈ P) : σ = 1 := by
  apply D.gen_ext (D.generated n)
  intro i _
  change σ (D.z i) = D.z i
  have h : σ (D.z i)^2 = D.z i^2 := by rw [← map_pow,D.zsq,σ.commutes]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact h
  have e : σ • D.zInt i = -D.zInt i := Subtype.ext h
  have hv := he i
  rw [e,neg_sub_left] at hv
  have hm : (2:𝓞 (D.K n)) * D.zInt i ∈ P := by simpa [two_mul] using P.neg_mem hv
  rcases hP.mem_or_mem hm with h2|hz
  · exact (ht ((D.integer_mem P 2).mp (by simpa using h2))).elim
  · have hm := P.pow_mem_of_mem hz 2 (by decide)
    rw [D.zInt_sq,D.integer_mem (p:=p)] at hm
    exact (hu i hm).elim

theorem unramified_units (n p : ℕ) (hp : p.Prime) (ht : ¬ (p:ℤ) ∣ 2)
    (hu : ∀ i : Fin n, ¬ (p:ℤ) ∣ D.intRad i) :
    (primeZ p).ramificationIdxIn (𝓞 (D.K n)) = 1 := by
  let _ := primeZ_max hp
  obtain ⟨⟨P,hP,hL⟩⟩ := (inferInstance : Nonempty (D.Places n p))
  have hm : P.inertia (Gal(D.K n/ℚ)) = ⊥ := by
    apply bot_unique
    intro σ h
    exact Subgroup.mem_bot.mpr (D.fix_unit ht hu P σ (fun i => h (D.zInt i)))
  rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(D.K n/ℚ)) (primeZ p) P, hm]
  simp

theorem places_count (avoid : ¬ D.good 85121) (n p : ℕ) (hp : p.Prime)
    (ht : ¬ (p:ℤ) ∣ 2) (hu : ∀ i : Fin n, ¬ (p:ℤ) ∣ D.intRad i) :
    Nat.card (D.Places n p) * D.residue n p = 2^n := by
  let _ := primeZ_max hp
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (primeZ p) (𝓞 (D.K n)) (Gal(D.K n/ℚ))
  rw [D.unramified_units n p hp ht hu,one_mul,IsGalois.card_aut_eq_finrank,
    (D.tower avoid).2.1,Set.ncard_def] at h
  exact h

theorem residue_split (n p : ℕ) (hp : p.Prime) (ht : ¬ (p:ℤ) ∣ 2)
    (hu : ∀ i : Fin n, ¬ (p:ℤ) ∣ D.intRad i)
    (hs : ∀ i : Fin n, ∃ a : ℤ, (p:ℤ) ∣ D.intRad i - a^2) :
    D.residue n p = 1 := by
  let _ := primeZ_max hp
  obtain ⟨⟨P,hP,hL⟩⟩ := (inferInstance : Nonempty (D.Places n p))
  have hm : MulAction.stabilizer (Gal(D.K n/ℚ)) P = ⊥ := by
    apply bot_unique
    intro σ h
    apply Subgroup.mem_bot.mpr
    apply D.fix_unit ht hu P σ
    intro i
    obtain ⟨a,ha⟩ := hs i
    have he : (D.zInt i - a) * (D.zInt i + a) ∈ P := by
      rw [mul_comm,← sq_sub_sq,D.zInt_sq]
      simpa using (D.integer_mem P _).mpr ha
    have ex : ∃ b : ℤ, D.zInt i - b ∈ P := by
      rcases hP.mem_or_mem he with hv|hv
      · exact ⟨a,hv⟩
      · exact ⟨-a,by simpa using hv⟩
    obtain ⟨b,hb⟩ := ex
    have t := Ideal.smul_mem_pointwise_smul σ _ P hb
    have hb' : σ • (b : 𝓞 (D.K n)) = b :=
      map_intCast (MulSemiringAction.toRingHom (Gal(D.K n/ℚ)) (𝓞 (D.K n)) σ) b
    rw [MulAction.mem_stabilizer_iff.mp h,smul_sub,hb'] at t
    simpa using P.sub_mem t hb
  have h := Ideal.card_stabilizer_eq (G := Gal(D.K n/ℚ)) (primeZ p) P
  rw [hm,D.unramified_units n p hp ht hu,one_mul] at h
  simpa [residue] using h.symm

end
#print axioms unramified_units
#print axioms places_count
#print axioms residue_split
end Seven.Tower.Primes.Data
