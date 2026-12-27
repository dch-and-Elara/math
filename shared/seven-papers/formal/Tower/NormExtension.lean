import Tower.NormInitial

open NumberField Ideal
open scoped Pointwise
namespace Seven.Tower.Primes.Data
noncomputable section
attribute [local instance] normNumberField normGalois
variable (D : Data)

theorem prime_factors (avoid : ¬ D.good 85121) (n p : ℕ) (hp : p.Prime) :
    Nat.card (D.Places n p) *
      ((primeZ p).ramificationIdxIn (𝓞 (D.K n)) * D.residue n p) = 2^n := by
  let _ := primeZ_max hp
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (primeZ p) (𝓞 (D.K n)) (Gal(D.K n/ℚ))
  rw [IsGalois.card_aut_eq_finrank,(D.tower avoid).2.1,Set.ncard_def] at h
  exact h

theorem rational_places (avoid : ¬ D.good 85121) (p : ℕ) (hp : p.Prime) :
    Nat.card (D.Places 0 p) = 1 ∧ (primeZ p).ramificationIdxIn (𝓞 (D.K 0)) = 1 ∧
      D.residue 0 p = 1 := by
  have h := D.prime_factors avoid 0 p hp
  simpa using h

/-- At a totally ramified quadratic step an old split prime has
stabilizer of size at most two upstairs. Only the last sign can change. -/
theorem upper_split (n p : ℕ) (hp : p.Prime) (ht : ¬ (p:ℤ) ∣ 2)
    (hu : ∀ i : Fin n, ¬ (p:ℤ) ∣ D.intRad i)
    (he : (primeZ p).ramificationIdxIn (𝓞 (D.K (n+1))) = 2)
    (hf : D.residue n p = 1) : D.residue (n+1) p = 1 := by
  classical
  let _ := primeZ_max hp
  obtain ⟨⟨P,hP,hL⟩⟩ := (inferInstance : Nonempty (D.Places (n+1) p))
  let G := MulAction.stabilizer (Gal(D.K (n+1)/ℚ)) P
  have sign (σ : G) (i : Fin (n+1)) :
      σ.val (D.z i) = D.z i ∨ σ.val (D.z i) = -D.z i :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow,D.zsq,σ.val.commutes])
  have fixed (σ : G) (i : Fin n) : σ.val (D.z i.castSucc) = D.z i.castSucc := by
    obtain ⟨a,ha⟩ := D.split_implies_squares n p hp hf i
    let k := i.castSucc
    have hm : (D.zInt k - a) * (D.zInt k + a) ∈ P := by
      rw [mul_comm,← sq_sub_sq,D.zInt_sq]
      simpa [k] using (D.integer_mem P _).mpr ha
    obtain ⟨b,hb⟩ : ∃ b : ℤ, D.zInt k - b ∈ P := by
      rcases hP.mem_or_mem hm with hh|hh
      · exact ⟨a,hh⟩
      · exact ⟨-a,by simpa using hh⟩
    have t := Ideal.smul_mem_pointwise_smul σ.val _ P hb
    have hb' : σ.val • (b : 𝓞 (D.K (n+1))) = b :=
      map_intCast (MulSemiringAction.toRingHom (Gal(D.K (n+1)/ℚ)) (𝓞 (D.K (n+1))) σ.val) b
    rw [MulAction.mem_stabilizer_iff.mp σ.property,smul_sub,hb'] at t
    rcases sign σ k with h|h
    · exact h
    have e : σ.val • D.zInt k = -D.zInt k := Subtype.ext h
    have hv : σ.val • D.zInt k - D.zInt k ∈ P := by simpa using P.sub_mem t hb
    rw [e,neg_sub_left] at hv
    have hm : (2:𝓞 (D.K (n+1))) * D.zInt k ∈ P := by simpa [two_mul] using P.neg_mem hv
    rcases hP.mem_or_mem hm with h2|hz
    · exact (ht ((D.integer_mem P 2).mp (by simpa using h2))).elim
    have hm := P.pow_mem_of_mem hz 2 (by decide)
    rw [D.zInt_sq,D.integer_mem (p:=p)] at hm
    exact (hu i hm).elim
  let f : G → Bool := fun σ => decide (σ.val (D.z (Fin.last n)) = D.z (Fin.last n))
  have hi : Function.Injective f := by
    intro σ τ e
    apply Subtype.ext
    apply D.gen_ext (D.generated _)
    intro i _
    change σ.val (D.z i) = τ.val (D.z i)
    refine Fin.lastCases ?_ (fun j => (fixed σ j).trans (fixed τ j).symm) i
    simp only [f,decide_eq_decide] at e
    by_cases ha : σ.val (D.z (Fin.last n)) = D.z (Fin.last n)
    · exact ha.trans (e.mp ha).symm
    exact ((sign σ _).resolve_left ha).trans ((sign τ _).resolve_left (mt e.mpr ha)).symm
  have hc : Nat.card G ≤ 2 := by simpa using Nat.card_le_card_of_injective f hi
  unfold G at hc
  rw [Ideal.card_stabilizer_eq (G := Gal(D.K (n+1)/ℚ)) (primeZ p) P,he] at hc
  unfold residue
  have h := D.residue_one_two (n+1) p hp
  unfold residue at h
  omega

theorem ramified_places (avoid : ¬ D.good 85121) (n p : ℕ) (hp : p.Prime)
    (ht : ¬ (p:ℤ) ∣ 2) (hu : ∀ i : Fin n, ¬ (p:ℤ) ∣ D.intRad i)
    (he : (primeZ p).ramificationIdxIn (𝓞 (D.K (n+1))) = 2) :
    D.residue (n+1) p = D.residue n p ∧
      Nat.card (D.Places (n+1) p) = Nat.card (D.Places n p) := by
  have hf : D.residue (n+1) p = D.residue n p := by
    rcases D.residue_one_two n p hp with h|h
    · exact (D.upper_split n p hp ht hu he h).trans h.symm
    rcases D.residue_one_two (n+1) p hp with k|k
    · have hn := D.residue_split n p hp ht hu
        (fun i => D.split_implies_squares (n+1) p hp k i.castSucc)
      omega
    exact k.trans h.symm
  refine ⟨hf,?_⟩
  have h := D.prime_factors avoid (n+1) p hp
  rw [he,hf,pow_succ,mul_comm 2,← mul_assoc] at h
  have ht' := D.residue_one_two n p hp
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D.residue n p)
    ((Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h).trans (D.places_count avoid n p hp ht hu).symm)

theorem new_upper (avoid : ¬ D.good 85121) (j : ℕ) (p : ℕ)
    (hs : p = D.P j ∨ p = D.Q j) :
    D.residue (j+3) p = D.residue (j+2) p ∧
      Nat.card (D.Places (j+3) p) = 2^(j+2) / D.residue (j+2) p := by
  obtain ⟨k,hk,rfl⟩ : ∃ k, 2*j ≤ k ∧ D.seq k = p := by
    rcases hs with rfl|rfl
    · exact ⟨_,le_rfl,rfl⟩
    exact ⟨2*j+1,by omega,rfl⟩
  have he : (primeZ (D.seq k)).ramificationIdxIn (𝓞 (D.K (j+3))) = 2 := by
    rcases hs with h|h
    · rw [h]; exact (D.at_pair_upper avoid j).1
    rw [h]; exact (D.at_pair_upper avoid j).2
  obtain ⟨t,u⟩ := D.old_units avoid j k hk
  exact (D.ramified_places avoid (j+2) _ (D.prime _ (D.ok k).1) t u he).imp_right
    (fun h => h.trans (D.at_new avoid j k hk).2.2)

theorem initial_upper (avoid : ¬ D.good 85121) :
    (D.residue 1 79 = 1 ∧ Nat.card (D.Places 1 79) = 1) ∧
    ∀ p, p = 19 ∨ p = 85121 → D.residue 2 p = 1 ∧ Nat.card (D.Places 2 p) = 2 := by
  obtain ⟨a,b,c⟩ := D.initial_ramification
  constructor
  · obtain ⟨f,g⟩ := D.ramified_places avoid 0 79 (by norm_num) (by decide) (fun i => Fin.elim0 i) a
    obtain ⟨g',_,f'⟩ := D.rational_places avoid 79 (by norm_num)
    exact ⟨f.trans f',g.trans g'⟩
  intro p h
  have hp : p.Prime := by rcases h with rfl|rfl <;> norm_num
  have hu : ∀ i : Fin 1, ¬ (p:ℤ) ∣ D.intRad i := by
    intro i; fin_cases i; rcases h with rfl|rfl <;> norm_num [intRad]
  have he : (primeZ p).ramificationIdxIn (𝓞 (D.K 2)) = 2 := by
    rcases h with rfl|rfl
    · exact b
    exact c
  obtain ⟨f,g⟩ := D.ramified_places avoid 1 p hp (by rcases h with rfl|rfl <;> decide) hu he
  obtain ⟨_,f',g'⟩ := D.base_split avoid p h
  exact ⟨f.trans f',g.trans g'⟩

end
#print axioms initial_upper
#print axioms rational_places
#print axioms ramified_places
#print axioms new_upper
end Seven.Tower.Primes.Data
