import Tower.NormPlacesBranches

open NumberField
namespace Seven.Tower.Norm
open Primes Jacobian Seven.Tower.Uniform SignAction Finset
noncomputable section
attribute [local instance] Primes.Data.normNumberField

theorem intRad_cast (D : Data) (n : ℕ) : (D.intRad n : ℚ) = D.radicand n := by
  match n with
  | 0 | 1 | j+2 => norm_num [Data.intRad,Data.radicand]

theorem packet_nat_exact_int {D : Data} {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (inPacket : p ∈ packetSupport D s) :
    (p : ℤ) ∣ (integralPacket D s : ℤ) ∧ ¬ (p : ℤ)^2 ∣ (integralPacket D s : ℤ) := by
  exact ⟨by exact_mod_cast (packet_dvd hp).mpr inPacket,by exact_mod_cast packet_exact hp inPacket⟩

theorem exact_mul_unit {p : ℕ} (hp : p.Prime) {t u : ℤ} (unit : ¬ (p : ℤ) ∣ u)
    (ht : (p : ℤ) ∣ t) (ht2 : ¬ (p : ℤ)^2 ∣ t) :
    (p : ℤ) ∣ u*t ∧ ¬ (p : ℤ)^2 ∣ u*t := by
  refine ⟨dvd_mul_of_dvd_right ht _,?_⟩
  obtain ⟨x,hx⟩ := ht
  have nz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx' : ¬ (p : ℤ) ∣ x := by
    intro h
    exact ht2 (by rw [hx,pow_two]; exact mul_dvd_mul_left _ h)
  rw [hx,show u*((p : ℤ)*x) = (p : ℤ)*(u*x) by ring,pow_two,mul_dvd_mul_iff_left nz,
    (Nat.prime_iff_prime_int.mp hp).dvd_mul]
  exact not_or.mpr ⟨unit,hx'⟩

theorem pair_unit_outside {D : Data} {j p : ℕ} (hp : p.Prime)
    (hne : p ≠ D.P j ∧ p ≠ D.Q j) : ¬ (p : ℤ) ∣ D.intRad (j+2) := by
  have no {q} (hq : q.Prime) (ne : p ≠ q) : ¬ (p : ℤ) ∣ (q : ℤ) := by
    rw [Int.natCast_dvd_natCast,Nat.dvd_prime hq]
    exact not_or.mpr ⟨hp.ne_one,ne⟩
  rw [Data.intRad,(Nat.prime_iff_prime_int.mp hp).dvd_mul]
  exact not_or.mpr ⟨no (D.prP j) hne.1,no (D.prQ j) hne.2⟩

theorem oldBad_of_div {p : ℕ} (hp : p.Prime) (hd : p ∣ 2*3*11*71) : p ∈ oldBad := by
  have div {q : ℕ} (hq : q.Prime) (h : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one
  simp only [oldBad,mem_insert,mem_singleton]
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact .inl (div Nat.prime_two h)
      · exact .inr (.inl (div (by decide) h))
    · exact .inr (.inr (.inl (div (by decide) h)))
  · exact .inr (.inr (.inr (div (by decide) h)))

section
variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
  {B : FieldInputs N} (F : PrimeFamily B) (C : FiniteCompletions F.D)
  (G : GoodReductionRules F.D C) (Q : QuarticRules F.D)

include G Q in
theorem first_outside_finite (s : Finset ℕ) (b : Bool) {p : ℕ} (hp : p.Prime)
    {w : FinitePlace (F.D.K 0)} (above : overPrime w p)
    (bad : p ∉ oldBad) (h79 : p ≠ 79) : (finiteLocal F.D 0 (firstTwist F.D s b) w).Outside := by
  classical
  by_cases h : p = 19 ∨ p = 85121
  · exact first_split_at_finite C above (Or.inr (Or.inr h))
  have h19 : p ≠ 19 := fun e => h (.inl e)
  have h85 : p ≠ 85121 := fun e => h (.inr e)
  let _ : Fact p.Prime := ⟨hp⟩
  have odd : p ≠ 2 := fun e => bad (e.symm ▸ by simp [oldBad])
  have unit : ¬ (p : ℤ) ∣ (-79 : ℤ) := by
    rw [Int.dvd_neg]
    change ¬ (p : ℤ) ∣ ((79:ℕ):ℤ)
    rw [Int.natCast_dvd_natCast,Nat.dvd_prime (by decide : Nat.Prime 79)]
    exact not_or.mpr ⟨hp.ne_one,h79⟩
  rw [← firstIntegral_cast]
  by_cases mem : p ∈ packetSupport F.D s
  · have pair := packet_nat_exact_int hp mem
    obtain ⟨h1,h2⟩ := exact_mul_unit hp (first_seed_unit hp h19 h85 b) pair.1 pair.2
    have rat := F.D.rational_places F.avoid p hp
    exact outside_at_future C Q odd above rat.2.1 (.inl rat.2.2) (F.inert p (packet_new mem))
      (fun h => bad (oldBad_of_div hp h)) _ (-79) rfl h1 h2 unit
  · exact G.outside_at_unit odd above _ (separable_unit bad (first_unit hp h19 h85 mem b)) (-79) rfl unit

include G Q in
theorem second_outside_finite (s : Finset ℕ) {p : ℕ} (hp : p.Prime)
    {w : FinitePlace (F.D.K 1)} (above : overPrime w p)
    (h2 : p ≠ 2) (h19 : p ≠ 19) (h85 : p ≠ 85121) :
    (finiteLocal F.D 1 (packet F.D s) w).Outside := by
  classical
  by_cases h : p = 3 ∨ p = 11 ∨ p = 71
  · exact second_split_at_finite C above F.avoid h
  have bad : p ∉ oldBad := by simp only [oldBad,mem_insert,mem_singleton]; tauto
  have unit := first_seed_unit hp h19 h85 true
  change ¬ (p : ℤ) ∣ (-1617299 : ℤ) at unit
  have step : F.D.radicand 1 = ((-1617299 : ℤ) : ℚ) := by norm_num [Data.radicand]
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← integralPacket_cast]
  by_cases mem : p ∈ packetSupport F.D s
  · have good := packet_new mem
    have big := F.prime_large good
    have ht : ¬ (p : ℤ) ∣ 2 := by
      change ¬ (p : ℤ) ∣ ((2 : ℕ) : ℤ)
      rw [Int.natCast_dvd_natCast,Nat.dvd_prime Nat.prime_two]
      omega
    have hu : ∀ i : Fin 1, ¬ (p : ℤ) ∣ F.D.intRad i := by
      intro i; fin_cases i
      change ¬ (p : ℤ) ∣ -79
      rw [Int.dvd_neg]
      change ¬ (p : ℤ) ∣ ((79 : ℕ) : ℤ)
      rw [Int.natCast_dvd_natCast,Nat.dvd_prime (by decide : Nat.Prime 79)]
      omega
    obtain ⟨h1,h2'⟩ := packet_nat_exact_int hp mem
    exact outside_at_future C Q h2 above (F.D.unramified_units 1 p hp ht hu)
      (F.D.residue_one_two _ _ hp) (F.inert p good) (fun h => bad (oldBad_of_div hp h))
      _ (-1617299) step h1 h2' unit
  · have h : ¬ (p : ℤ) ∣ (integralPacket F.D s : ℤ) := by
      rw [Int.natCast_dvd_natCast]; exact mt (packet_dvd hp).mp mem
    exact G.outside_at_unit h2 above _ (separable_unit bad h) (-1617299) step unit

include G Q in
theorem higher_outside_finite (matchC : ConductorMatches F) (j : ℕ) (s : Finset ℕ)
    (future : ∀ i ∈ s, j < i) {p : ℕ} (hp : p.Prime) {w : FinitePlace (F.D.K (j+2))}
    (above : overPrime w p) (ne : p ≠ F.D.P j ∧ p ≠ F.D.Q j) :
    (finiteLocal F.D (j+2) (packet F.D s) w).Outside := by
  classical
  by_cases bad : p ∈ oldBad
  · exact higher_split_at_bad C matchC j above bad
  by_cases fixed : p = 19 ∨ p = 79
  · apply actual_split_outside F.D (j+2) (packet F.D s) (.inr w)
    change IsSquare (localRat F.D (j+2) (.inr w) (F.D.radicand (j+2)))
    rw [show F.D.radicand (j+2) = packet F.D {j} by simp [packet]]
    exact packet_square_at_place C matchC _ above _ (by tauto)
  let _ : Fact p.Prime := ⟨hp⟩
  have odd : p ≠ 2 := fun e => bad (e.symm ▸ by simp [oldBad])
  have unit := pair_unit_outside hp ne
  rw [← integralPacket_cast]
  by_cases mem : p ∈ packetSupport F.D s
  · obtain ⟨k,hk,rfl⟩ := packet_later mem future
    have v := F.D.at_new F.avoid j k (by omega)
    have h := packet_nat_exact_int hp mem
    exact outside_at_future C Q odd above v.1 v.2.1 (F.inert _ (F.D.ok k).1)
      (fun h => bad (oldBad_of_div hp h)) _ _ (intRad_cast _ _).symm h.1 h.2 unit
  · have h : ¬ (p : ℤ) ∣ (integralPacket F.D s : ℤ) := by
      rw [Int.natCast_dvd_natCast]; exact mt (packet_dvd hp).mp mem
    exact G.outside_at_unit odd above _ (separable_unit bad h) _ (intRad_cast _ _).symm unit

include G in
theorem higher_fresh_finite (j : ℕ) (s : Finset ℕ) {k : ℕ} (hk : k = 2*j ∨ k = 2*j+1)
    (future : ∀ i ∈ s, j < i) {w : FinitePlace (F.D.K (j+2))} (above : overPrime w (F.D.seq k)) :
    (finiteLocal F.D (j+2) (packet F.D s) w).Good (F.D.seq k) (F.D.residue (j+2) (F.D.seq k)) := by
  have hp := F.D.prime _ (F.D.ok k).1
  let _ : Fact (F.D.seq k).Prime := ⟨hp⟩
  have big := F.prime_large (F.D.ok k).1
  have odd : F.D.seq k ≠ 2 := by omega
  have unram := (F.D.at_new F.avoid j k (by omega)).1
  have eq : (F.D.intRad (j+2) : ℤ) = ((F.D.P j*F.D.Q j : ℕ) : ℤ) := by simp [Data.intRad]
  have h : (F.D.seq k : ℤ) ∣ F.D.intRad (j+2) ∧ ¬ (F.D.seq k : ℤ)^2 ∣ F.D.intRad (j+2) := by
    rw [eq]
    rcases hk with rfl | rfl
    · exact_mod_cast (pair_exact (D := F.D) j).1
    · exact_mod_cast (pair_exact (D := F.D) j).2
  rw [← integralPacket_cast]
  exact G.good_of_ramified odd above _ (fresh_separable F.D hk future)
    (C.uniformizerInertia _ w _ hp odd above unram _ (intRad_cast _ _).symm h.1 h.2)

end
end
#print axioms first_outside_finite
#print axioms second_outside_finite
#print axioms higher_outside_finite
#print axioms higher_fresh_finite
end Seven.Tower.Norm
