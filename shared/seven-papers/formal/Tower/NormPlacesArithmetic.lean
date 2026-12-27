import Tower.CurveProfiles
import Tower.UniformFullRay

open NumberField
namespace Seven.Tower.Norm
open Primes Finset
noncomputable section
attribute [local instance] Primes.Data.normNumberField

def packetSupport (D : Data) (s : Finset ℕ) : Finset ℕ :=
  s.biUnion (fun i => {D.P i, D.Q i})

theorem packet_mem {D : Data} {s : Finset ℕ} {p : ℕ} : p ∈ packetSupport D s ↔
    ∃ i ∈ s, p = D.P i ∨ p = D.Q i := by
  simp only [packetSupport,mem_biUnion,mem_insert,mem_singleton]

theorem packet_dvd {D : Data} {s : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    p ∣ integralPacket D s ↔ p ∈ packetSupport D s := by
  rw [integralPacket,hp.prime.dvd_finsetProd_iff,packet_mem]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  rw [hp.dvd_mul, Nat.dvd_prime (D.prP i), Nat.dvd_prime (D.prQ i)]
  simp only [hp.ne_one,false_or]

theorem packet_new {D : Data} {s : Finset ℕ} {p : ℕ} (hp : p ∈ packetSupport D s) : D.good p := by
  obtain ⟨i,_,rfl | rfl⟩ := packet_mem.mp hp
  · exact (D.ok (2*i)).1
  · exact (D.ok (2*i+1)).1

theorem packet_later {D : Data} {s : Finset ℕ} {p j : ℕ} (hp : p ∈ packetSupport D s)
    (future : ∀ i ∈ s, j < i) :
    ∃ k, 2*j+1 < k ∧ D.seq k = p := by
  obtain ⟨i,hi,rfl | rfl⟩ := packet_mem.mp hp
  · exact ⟨2*i,by have := future i hi; omega,rfl⟩
  · exact ⟨2*i+1,by have := future i hi; omega,rfl⟩

theorem pair_exact {D : Data} (i : ℕ) :
    (D.P i ∣ D.P i*D.Q i ∧ ¬ (D.P i)^2 ∣ D.P i*D.Q i) ∧
    (D.Q i ∣ D.P i*D.Q i ∧ ¬ (D.Q i)^2 ∣ D.P i*D.Q i) := by
  have ne : D.P i ≠ D.Q i := (D.increasing (show 2*i < 2*i+1 by omega)).ne
  have one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : ¬ p^2 ∣ p*q := by
    rw [pow_two, Nat.mul_dvd_mul_iff_left hp.pos, Nat.dvd_prime hq]
    exact not_or.mpr ⟨hp.ne_one,h⟩
  refine ⟨⟨dvd_mul_right _ _,one (D.prP i) (D.prQ i) ne⟩,dvd_mul_left _ _,?_⟩
  rw [mul_comm]
  exact one (D.prQ i) (D.prP i) ne.symm

def oldBad : Finset ℕ := {2,3,11,71}

def normPrimes (D : Data) (m : ℕ) : Finset ℕ :=
  oldBad ∪ {19,79,85121} ∪ packetSupport D (range m)

def overPrime {D : Data} {n : ℕ} (w : FinitePlace (D.K n)) (p : ℕ) : Prop :=
  w.maximalIdeal.asIdeal.LiesOver (Data.primeZ p)

theorem finite_prime {D : Data} {n : ℕ} (w : FinitePlace (D.K n)) :
    ∃ p : ℕ, p.Prime ∧ overPrime w p := by
  let I := w.maximalIdeal.asIdeal
  have hI : I.IsPrime := w.maximalIdeal.isPrime
  have hp : (I.under ℤ).IsPrime := hI.under ℤ
  have hn : I.under ℤ ≠ ⊥ := fun h => w.maximalIdeal.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
  let a := Submodule.IsPrincipal.generator (I.under ℤ)
  have ha : Ideal.span {a} = I.under ℤ := Ideal.span_singleton_generator _
  have hna : a ≠ 0 := fun h => hn (by rw [← ha,h,Ideal.span_singleton_zero])
  have hpa : Prime a := (Ideal.span_singleton_prime hna).mp (ha.symm ▸ hp)
  have hsp : Data.primeZ a.natAbs = I.under ℤ := by
    rw [← ha,Data.primeZ,Ideal.span_singleton_eq_span_singleton,Int.associated_iff_natAbs]
    exact Int.natAbs_natCast _
  exact ⟨a.natAbs,Int.prime_iff_natAbs_prime.mp hpa,⟨hsp⟩⟩

def aboveFinset (D : Data) (n p : ℕ) : Finset (FinitePlace (D.K n)) := by
  classical
  exact if hp : p.Prime then
    let _ := Data.primeZ_max hp
    Finset.univ.image (Step.finitePlace (D := D) (n := n) hp)
  else ∅

def normSupport (D : Data) (n m : ℕ) : Finset (FinitePlace (D.K n)) := by
  classical
  exact (normPrimes D m).biUnion (aboveFinset D n)

theorem support_contains {D : Data} {n m p : ℕ} (hp : p.Prime) (h : p ∈ normPrimes D m)
    (w : D.Places n p) : Step.finitePlace hp w ∈ normSupport D n m := by
  classical
  let _ := Data.primeZ_max hp
  unfold normSupport
  apply mem_biUnion.mpr
  exact ⟨p,h,by simp only [aboveFinset,dite_eq_left hp]; exact mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩

theorem first_in_support {D : Data} (m : ℕ) (i : Fin 6) (hi : i ≠ 0)
    (w : D.Places 0 (Step.firstPrime i)) :
    Step.finitePlace (Step.firstPrime_isPrime hi) w ∈ normSupport D 0 m := by
  apply support_contains _ _ w
  fin_cases i <;> first | exact (hi rfl).elim | simp [Step.firstPrime,normPrimes,oldBad]

theorem second_in_support {D : Data} (m p : ℕ) (h : p = 19 ∨ p = 85121)
    (hp : p.Prime) (w : D.Places 1 p) : Step.finitePlace hp w ∈ normSupport D 1 m := by
  apply support_contains hp _ w
  rcases h with rfl | rfl <;> simp [normPrimes]

theorem pair_in_support {D : Data} {j m p : ℕ} (hj : j < m) (h : p = D.P j ∨ p = D.Q j)
    (hp : p.Prime) (w : D.Places (j+2) p) : Step.finitePlace hp w ∈ normSupport D (j+2) m := by
  apply support_contains hp _ w
  exact mem_union_right _ (packet_mem.mpr ⟨j,mem_range.mpr hj,h⟩)

theorem second_degree_one {D : Data} (avoid : ¬ D.good 85121) {p : ℕ}
    (h : p = 2 ∨ p = 11 ∨ p = 19 ∨ p = 85121) :
    (Data.primeZ p).ramificationIdxIn (𝓞 (D.K 1)) = 1 ∧ D.residue 1 p = 1 := by
  rcases h with rfl | rfl | h
  · obtain ⟨f,c⟩ := D.split2 avoid
    have e := D.prime_factors avoid 1 2 Nat.prime_two
    rw [c,f,mul_one] at e
    exact ⟨by omega,f⟩
  · obtain ⟨f,c⟩ := D.split11 avoid
    have e := D.prime_factors avoid 1 11 (by decide)
    rw [c,f,mul_one] at e
    exact ⟨by omega,f⟩
  · exact ⟨(D.base_split avoid _ h).1,(D.base_split avoid _ h).2.1⟩

theorem complex_from_first {D : Data} {n : ℕ} (hn : 0 < n)
    (w : InfinitePlace (D.K n)) : w.IsComplex := by
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro real
  let e := InfinitePlace.embedding_of_isReal real
  have h : (D.z (⟨0,hn⟩ : Fin n))^2 = (-79 : D.K n) := by
    simpa [Data.intRad] using D.sq_intRad (⟨0,hn⟩ : Fin n)
  have he : (e (D.z (⟨0,hn⟩ : Fin n)))^2 = (-79 : ℝ) := by
    simpa only [map_pow,map_neg,map_ofNat] using congrArg e h
  nlinarith [sq_nonneg (e (D.z (⟨0,hn⟩ : Fin n)))]

end
#print axioms finite_prime
#print axioms support_contains
#print axioms second_degree_one
#print axioms complex_from_first
end Seven.Tower.Norm
