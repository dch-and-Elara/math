import Tower.NormRamified
import Tower.NormSeed
import Mathlib.Tactic.ComputeDegree

open NumberField Ideal
open scoped Pointwise
namespace Seven.Tower.Primes.Data
noncomputable section
attribute [local instance] normNumberField normGalois
variable (D : Data)

theorem initial_ramification :
    (primeZ 79).ramificationIdxIn (𝓞 (D.K 1)) = 2 ∧
    (primeZ 19).ramificationIdxIn (𝓞 (D.K 2)) = 2 ∧
    (primeZ 85121).ramificationIdxIn (𝓞 (D.K 2)) = 2 := by
  refine ⟨D.index_two 0 _ (by norm_num) (by decide) (fun i => Fin.elim0 i) ?_ ?_,
    D.index_two 1 _ (by norm_num) (by decide) ?_ ?_ ?_,
    D.index_two 1 _ (by norm_num) (by decide) ?_ ?_ ?_⟩
  all_goals try intro i; fin_cases i
  all_goals norm_num [intRad]

theorem split11 (avoid : ¬ D.good 85121) :
    D.residue 1 11 = 1 ∧ Nat.card (D.Places 1 11) = 2 := by
  have hp : Nat.Prime 11 := by norm_num
  have ht : ¬ ((11 : ℕ):ℤ) ∣ 2 := by decide
  have hu : ∀ i : Fin 1, ¬ ((11 : ℕ):ℤ) ∣ D.intRad i := by
    intro i; fin_cases i; norm_num [intRad]
  have he := D.residue_split 1 11 hp ht hu (fun i => ⟨3,by fin_cases i; norm_num [intRad]⟩)
  exact ⟨he,by simpa [he] using D.places_count avoid 1 11 hp ht hu⟩

theorem inert_old (avoid : ¬ D.good 85121) (p : ℕ) (hs : p = 3 ∨ p = 71) :
    D.residue 1 p = 2 ∧ Nat.card (D.Places 1 p) = 1 := by
  have h : Nat.Prime p := by rcases hs with rfl|rfl <;> norm_num
  have ht : ¬ (p:ℤ) ∣ 2 := by rcases hs with rfl|rfl <;> decide
  have hu : ∀ i : Fin 1, ¬ (p:ℤ) ∣ D.intRad i := by
    intro i; fin_cases i; rcases hs with rfl|rfl <;> norm_num [intRad]
  have hd : D.residue 1 p ≠ 1 := by
    intro he
    obtain ⟨a,ha⟩ := D.split_implies_squares 1 p h he 0
    change (p:ℤ) ∣ -79 - a^2 at ha
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,sub_eq_zero] at ha
    have hn : ∀ w : ZMod p, w^2 ≠ ((-79:ℤ) : ZMod p) := by
      rcases hs with rfl|rfl <;> decide +kernel
    exact hn _ ha.symm
  have he := (D.residue_one_two _ _ h).resolve_left hd
  have hc := D.places_count avoid 1 p h ht hu
  rw [he] at hc
  exact ⟨he,by omega⟩

open Polynomial in
theorem split2 (avoid : ¬ D.good 85121) :
    D.residue 1 2 = 1 ∧ Nat.card (D.Places 1 2) = 2 := by
  let _ := primeZ_max Nat.prime_two
  obtain ⟨⟨P,hP,hL⟩⟩ := (inferInstance : Nonempty (D.Places 1 2))
  let z := D.z (0 : Fin 1)
  let r := (z + 1) / 2
  have hz : z^2 = -79 := by simpa [intRad] using D.sq_intRad (0 : Fin 1)
  have hr : r^2 - r + 20 = 0 := by unfold r; linear_combination hz/4
  have hi : IsIntegral ℤ r :=
    ⟨X^2-X+20,by monicity!, by simpa [map_ofNat] using hr⟩
  let w : 𝓞 (D.K 1) := ⟨r,hi⟩
  have hm : w * (w-1) = -20 := by
    apply Subtype.ext
    change r * (r-1) = -20
    linear_combination hr
  have hm' : w * (w-1) ∈ P := by
    rw [hm]; simpa using (D.integer_mem (p:=2) P (-20)).mpr (by decide)
  have ht : MulAction.stabilizer (Gal(D.K 1/ℚ)) P = ⊥ := by
    apply bot_unique
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    apply D.gen_ext (D.generated 1)
    intro i _
    fin_cases i
    change σ z = z
    have hs : σ z ^ 2 = z^2 := by rw [← map_pow,hz,map_neg,map_ofNat]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with e|e
    · exact e
    have hw : σ • w = 1-w := by
      apply Subtype.ext
      change σ r = 1-r
      unfold r
      rw [map_div₀,map_add,map_one,map_ofNat,e]; ring
    have stable (x : 𝓞 (D.K 1)) (hx : x ∈ P) : σ • x ∈ P :=
      (MulAction.mem_stabilizer_iff.mp hσ) ▸ Ideal.smul_mem_pointwise_smul σ x P hx
    exfalso
    apply hP.ne_top
    apply (Ideal.eq_top_iff_one P).mpr
    rcases hP.mem_or_mem hm' with hw'|hw'
    · have e' := stable _ hw'
      rw [hw] at e'
      simpa using P.add_mem e' hw'
    · have e' := stable _ hw'
      have hn : σ • (w-1) = -w := by
        let g := MulSemiringAction.toRingHom (Gal(D.K 1/ℚ)) (𝓞 (D.K 1)) σ
        change g (w-1) = _
        rw [map_sub,map_one,show g w = 1-w from hw]; ring
      rw [hn] at e'
      simpa using P.neg_mem (P.add_mem e' hw')
  have hc := Ideal.card_stabilizer_eq (G := Gal(D.K 1/ℚ)) (primeZ 2) P
  rw [ht,Subgroup.card_bot] at hc
  have hdeg := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (primeZ 2) (𝓞 (D.K 1)) (Gal(D.K 1/ℚ))
  rw [← hc,mul_one,IsGalois.card_aut_eq_finrank,(D.tower avoid).2.1] at hdeg
  exact ⟨Nat.eq_one_of_dvd_one (dvd_of_mul_left_eq _ hc.symm),hdeg⟩

end
#print axioms initial_ramification
#print axioms split2
#print axioms split11
#print axioms inert_old
end Seven.Tower.Primes.Data
