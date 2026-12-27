import Tower.UniformFullRay
import Tower.UniformCounts

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.SignAction
open Seven.Tower.Primes
noncomputable section

def scalarPlaces : List ℕ := [2,3,11,71,19,79,85121]
def squarePairPlaces : List ℕ := [2,3,11,71,19,79]

lemma scalar_mod {p q l : ℕ} (h : p%l = q%l) : (l:ℤ) ∣ (p:ℤ)-(q:ℤ) :=
  Int.ModEq.dvd (Int.ModEq.symm (show (p:ℤ) % l = (q:ℤ) % l by exact_mod_cast h))

variable {l : ℕ} [Fact l.Prime]

lemma congruent_product_odd (n q : ℕ) (h2 : l ≠ 2) (unit : ¬l ∣ q)
    (eq : n%l = q%l) : IsSquare ((n:ℚ_[l])*(q:ℚ_[l])) := by
  have h : (l:ℤ) ∣ ((n:ℤ)*(q:ℤ)) - (q:ℤ)^2 := by
    rw [show (n:ℤ)*(q:ℤ)-(q:ℤ)^2 = ((n:ℤ)-(q:ℤ))*q by ring]
    exact dvd_mul_of_dvd_left (scalar_mod eq) _
  have sqr := Padic.scalar_odd l ((n:ℤ)*(q:ℤ)) (q:ℤ) h2
    (mt Int.natCast_dvd_natCast.mp unit) h
  have hs := sqr.map (algebraMap ℤ_[l] ℚ_[l])
  simpa only [Int.cast_mul,Int.cast_natCast,map_mul,map_natCast] using hs

lemma congruent_product_two (n q : ℕ) (unit : ¬2 ∣ q)
    (eq : n%8 = q%8) : IsSquare ((n : ℚ_[2])*(q : ℚ_[2])) := by
  have h : (8:ℤ) ∣ ((n:ℤ)*(q:ℤ)) - (q:ℤ)^2 := by
    rw [show (n:ℤ)*(q:ℤ)-(q:ℤ)^2 = ((n:ℤ)-(q:ℤ))*q by ring]
    exact dvd_mul_of_dvd_left (scalar_mod eq) _
  have hs := (Padic.scalar_two ((n:ℤ)*(q:ℤ)) (q:ℤ)
    (mt Int.natCast_dvd_natCast.mp unit) h).map (algebraMap ℤ_[2] ℚ_[2])
  simpa only [Int.cast_mul,Int.cast_natCast,map_mul,map_natCast] using hs

theorem FullPrimeFamily.seed_ratio {B : Built} (F : FullPrimeFamily B)
    {p : ℕ} (hp : F.family.D.good p) (hl : l ∈ scalarPlaces) :
    cl (p:ℚ_[l]) = cl (seed (side p):ℚ_[l]) := by
  let q := seed (side p)
  have old : l ∈ oldSupport := by
    simp only [scalarPlaces,oldSupport,List.mem_cons,List.not_mem_nil,or_false] at hl ⊢
    tauto
  have hm := old_divides_conductor old
  have hg := F.family.good_seed (side p)
  have nq : ¬l ∣ q := by
    intro h
    have prime : l.Prime := Fact.out
    have e := ((Nat.dvd_prime (F.family.D.prime q hg)).mp h).resolve_left prime.ne_one
    have nq : q ∣ modulus := e ▸ hm
    exact (prime_not_dvd_modulus (F.family.D.prime _ hg) (F.family.large _ hg)) nq
  have prod : IsSquare ((p:ℚ_[l])*(q:ℚ_[l])) := by
    by_cases h : l = 2
    · subst l
      exact congruent_product_two p q nq (mod_transport (F.residues p hp) eight_dvd_modulus)
    · exact congruent_product_odd p q h nq (mod_transport (F.residues p hp) hm)
  apply (sq_eq _ _).mp
  have x0 : (p:ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (F.family.D.prime p hp).ne_zero
  have y0 : (q:ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (F.family.D.prime q hg).ne_zero
  rw [← cl_mul x0 y0,cl_eq]
  exact prod

lemma seed_pair_square (h : l ∈ squarePairPlaces) :
    IsSquare (941257 : ℚ_[l]) := by
  have lift (t : ℤ) (hs : IsSquare (t:ℤ_[l])) : IsSquare (t:ℚ_[l]) := by
    simpa only [map_intCast] using hs.map (algebraMap ℤ_[l] ℚ_[l])
  simp only [squarePairPlaces,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact lift 941257 (Padic.scalar_two 941257 1 (by decide) (by decide))
  · exact lift 941257 (Padic.scalar_odd 3 941257 1 (by decide) (by decide) (by decide))
  · exact lift 941257 (Padic.scalar_odd 11 941257 3 (by decide) (by decide) (by decide))
  · exact lift 941257 (Padic.scalar_odd 71 941257 9 (by decide) (by decide) (by decide))
  · exact lift 941257 (Padic.scalar_odd 19 941257 4 (by decide) (by decide) (by decide))
  · exact lift 941257 (Padic.scalar_odd 79 941257 29 (by decide) (by decide) (by decide))

lemma seed_scalar_eq (hl : l ∈ squarePairPlaces) : cl (1181:ℚ_[l]) = cl (797:ℚ_[l]) := by
  apply (sq_eq _ _).mp
  rw [← cl_mul (by norm_num) (by norm_num),show (1181:ℚ_[l])*797 = 941257 by norm_num,cl_eq]
  exact seed_pair_square hl

theorem FullPrimeFamily.column_eq {B : Built} (F : FullPrimeFamily B)
    {p : ℕ} (hp : F.family.D.good p) (hl : l ∈ squarePairPlaces) :
    cl (p:ℚ_[l]) = cl (797:ℚ_[l]) := by
  have mem : l ∈ scalarPlaces := by
    simp only [squarePairPlaces,scalarPlaces,List.mem_cons,List.not_mem_nil,or_false] at hl ⊢
    tauto
  rw [F.seed_ratio hp mem]
  cases side p
  · rfl
  · exact seed_scalar_eq hl

theorem FullPrimeFamily.pair_square {B : Built} (F : FullPrimeFamily B)
    {p q : ℕ} (hp : F.family.D.good p) (hq : F.family.D.good q) (hl : l ∈ squarePairPlaces) :
    IsSquare ((p:ℚ_[l])*(q:ℚ_[l])) := by
  rw [← cl_eq,cl_mul (Nat.cast_ne_zero.mpr (F.family.D.prime _ hp).ne_zero)
    (Nat.cast_ne_zero.mpr (F.family.D.prime _ hq).ne_zero),F.column_eq hp hl,F.column_eq hq hl,sq_id]

theorem FullPrimeFamily.paired_square {B : Built} (F : FullPrimeFamily B)
    (S : Finset ℕ) (hl : l ∈ squarePairPlaces) :
    IsSquare (((∏ i ∈ S, F.family.D.P i * F.family.D.Q i : ℕ) : ℚ_[l])) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Nat.cast_mul,Nat.cast_mul]
    exact (F.pair_square (F.family.D.ok (2*i)).1 (F.family.D.ok (2*i+1)).1 hl).mul ih

#print axioms FullPrimeFamily.column_eq
#print axioms FullPrimeFamily.paired_square
end
end Seven.Tower.Uniform
