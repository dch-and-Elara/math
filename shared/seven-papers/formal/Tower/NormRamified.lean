import Tower.NormBase

open NumberField Ideal
open scoped Pointwise
namespace Seven.Tower.Primes.Data
noncomputable section
attribute [local instance] normNumberField normGalois
variable (D : Data)

/-- An inertia element cannot change the sign of a unit radical. -/
theorem inertia_fixes {n p : ℕ} (ht : ¬ (p:ℤ) ∣ 2)
    (P : Ideal (𝓞 (D.K n))) [P.LiesOver (primeZ p)] [hP : P.IsPrime]
    (σ : P.inertia (Gal(D.K n/ℚ))) (i : Fin n) (hu : ¬ (p:ℤ) ∣ D.intRad i) :
    σ.val (D.z i) = D.z i := by
  have h : σ.val (D.z i)^2 = D.z i^2 := by rw [← map_pow,D.zsq,σ.val.commutes]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact h
  have e : σ.val • D.zInt i = -D.zInt i := Subtype.ext h
  have hv := σ.property (D.zInt i)
  rw [e,neg_sub_left] at hv
  have hm : (2:𝓞 (D.K n)) * D.zInt i ∈ P := by simpa [two_mul] using P.neg_mem hv
  rcases hP.mem_or_mem hm with h2|hz
  · exact (ht ((D.integer_mem P 2).mp (by simpa using h2))).elim
  · have hm := P.pow_mem_of_mem hz 2 (by decide)
    rw [D.zInt_sq,D.integer_mem (p:=p)] at hm
    exact (hu hm).elim

theorem index_two (n p : ℕ) (hp : p.Prime) (ht : ¬ (p:ℤ) ∣ 2)
    (hu : ∀ i : Fin n, ¬ (p:ℤ) ∣ D.intRad i)
    (hd : (p:ℤ) ∣ D.intRad n) (h2 : ¬ (p:ℤ)^2 ∣ D.intRad n) :
    (primeZ p).ramificationIdxIn (𝓞 (D.K (n+1))) = 2 := by
  classical
  let _ := primeZ_max hp
  obtain ⟨⟨P,hP,hL⟩⟩ := (inferInstance : Nonempty (D.Places (n+1) p))
  have hn := Ideal.ne_bot_of_liesOver_of_ne_bot
    (show primeZ p ≠ ⊥ by simp [primeZ,hp.ne_zero]) P
  have hi : P.ramificationIdx ℤ ≤ 2 := by
    let f : P.inertia (Gal(D.K (n+1)/ℚ)) → Bool :=
      fun σ => decide (σ.val (D.z (Fin.last n)) = D.z (Fin.last n))
    have hf : Function.Injective f := by
      intro σ τ e
      apply Subtype.ext
      apply D.gen_ext (D.generated _)
      intro i _
      change σ.val (D.z i) = τ.val (D.z i)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hs : σ.val (D.z (Fin.last n))^2 = D.z (Fin.last n)^2 := by
          rw [← map_pow,D.zsq,σ.val.commutes]
        have ht' : τ.val (D.z (Fin.last n))^2 = D.z (Fin.last n)^2 := by
          rw [← map_pow,D.zsq,τ.val.commutes]
        simp only [f,decide_eq_decide] at e
        by_cases ha : σ.val (D.z (Fin.last n)) = D.z (Fin.last n)
        · exact ha.trans (e.mp ha).symm
        · exact ((eq_or_eq_neg_of_sq_eq_sq _ _ hs).resolve_left ha).trans
            ((eq_or_eq_neg_of_sq_eq_sq _ _ ht').resolve_left (mt e.mpr ha)).symm
      · rw [D.inertia_fixes ht P σ j.castSucc (hu j),D.inertia_fixes ht P τ j.castSucc (hu j)]
    rw [← ramificationIdxIn_eq_ramificationIdx (primeZ p) P (Gal(D.K (n+1)/ℚ)),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(D.K (n+1)/ℚ)) (primeZ p) P]
    simpa using Nat.card_le_card_of_injective f hf
  have mult : multiplicity (primeZ p) (Ideal.span {D.intRad n}) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rwa [pow_one,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,primeZ,Ideal.mem_span_singleton]
    · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,primeZ,Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact h2
  have hm := Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul (primeZ p) P hn
    (Ideal.span {D.intRad n})
  have hz : algebraMap ℤ (𝓞 (D.K (n+1))) (D.intRad n) = D.zInt (Fin.last n)^2 :=
    (D.zInt_sq (Fin.last n)).symm
  rw [mult,mul_one,Ideal.map_span,Set.image_singleton,hz,← Ideal.span_singleton_pow,
    multiplicity_pow (Ideal.prime_of_isPrime hn hP)] at hm
  rw [ramificationIdxIn_eq_ramificationIdx (primeZ p) P (Gal(D.K (n+1)/ℚ))]
  have := P.ramificationIdx_pos ℤ
  omega

theorem at_pair_upper (avoid : ¬ D.good 85121) (j : ℕ) :
    (primeZ (D.P j)).ramificationIdxIn (𝓞 (D.K (j+3))) = 2 ∧
    (primeZ (D.Q j)).ramificationIdxIn (𝓞 (D.K (j+3))) = 2 := by
  have he : D.P j ≠ D.Q j := (D.increasing (show 2*j < 2*j+1 by omega)).ne
  obtain ⟨t,u⟩ := D.old_units avoid j (2*j) le_rfl
  obtain ⟨t',u'⟩ := D.old_units avoid j (2*j+1) (by omega)
  have nd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
      ¬ (p:ℤ)^2 ∣ (p:ℤ)*q := by
    rw [pow_two,mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero),
      Int.natCast_dvd_natCast]
    exact fun e => (Nat.dvd_prime hq).mp e |>.elim hp.ne_one hne
  exact ⟨D.index_two (j+2) _ (D.prP j) t u (dvd_mul_right _ _)
    (nd (D.prP j) (D.prQ j) he),
    D.index_two (j+2) _ (D.prQ j) t' u' (dvd_mul_left _ _)
      (by rw [intRad,mul_comm]; exact nd (D.prQ j) (D.prP j) he.symm)⟩

end
#print axioms index_two
#print axioms at_pair_upper
end Seven.Tower.Primes.Data
