import Tower.ResidueDegree

namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data IsDedekindDomain
noncomputable section
variable {N : IntermediateField ℚ L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
local instance : NumberField N := NumberField.of_module_finite ℚ N

def absMap (N : IntermediateField ℚ L) : 𝓞 N →+* O where
  toFun x := ⟨x.val.val, IsIntegral.map (N.val.restrictScalars ℤ) x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def initial (c : Bool) : 𝓞 K := if c then gammaQ else gammaP

namespace Fixed
variable (T : Fixed N)

def Unramified : Prop := ∀ p, T.good p → ∀ P : Ideal O, P.IsPrime →
  (p:O) ∈ P → (p:𝓞 N) ∉ (P.comap (absMap N))^2

def Anchored : Prop := ∀ c, ∃ P : Ideal O, AtPrime N (seed c) P (T.frob c) ∧
  T.contracted P = principal (initial c)

lemma good_big {p : ℕ} (hp : T.good p) : 3 < p := by
  have h := hp.2.1
  omega

def takePlace (unram : T.Unramified) {p : ℕ} (hp : T.good p) {P : Ideal O}
    {c : Bool} (h : AtPrime N p P (T.frob c)) : T.Marked p := by
  have pr := h.1
  have ov : (p:𝓞 N) ∈ P.comap (absMap N) := by
    rw [Ideal.mem_comap,map_natCast]
    exact h.2.1
  have nz : P.comap (absMap N) ≠ ⊥ := by
    intro e
    rw [e,Ideal.mem_bot] at ov
    exact Nat.cast_ne_zero.mpr hp.1.ne_zero ov
  exact ⟨⟨P.comap (absMap N),Ideal.comap_isPrime _ _,nz⟩,ov,
    unram _ hp P pr h.2.1,T.degree h hp.1 (T.good_big hp)⟩

theorem each (unram : T.Unramified) (anchors : T.Anchored) (p : ℕ) :
    ∃ x : 𝓞 K, (p = 797 → x = gammaP) ∧ (p = 1181 → x = gammaQ) ∧
      (T.good p → Algebra.norm ℚ x.val = (p:ℚ)^2 ∧
        ∃ v : Above N p, v.ord (T.incl x.val) = 1) := by
  have start (c : Bool) :
      Algebra.norm ℚ (initial c).val = (seed c:ℚ)^2 ∧
        ∃ v : Above N (seed c), v.ord (T.incl (initial c).val) = 1 := by
    obtain ⟨P,h,hP⟩ := anchors c
    exact (T.takePlace unram (T.seed_good c) h).realize (seed_prime c) hP
  by_cases hp : p = 797
  · subst p; exact ⟨gammaP,fun _ => rfl,by intro h; omega,fun _ => start false⟩
  by_cases hq : p = 1181
  · subst p; exact ⟨gammaQ,fun h => (hp h).elim,fun _ => rfl,fun _ => start true⟩
  by_cases hg : T.good p
  · obtain ⟨P,h⟩ := hg.2.2
    let M := T.takePlace unram hg h
    obtain ⟨x,hx⟩ := M.generator
    exact ⟨x,fun h => (hp h).elim,fun h => (hq h).elim,fun _ => M.realize hg.1 hx⟩
  · exact ⟨1,fun h => (hp h).elim,fun h => (hq h).elim,fun h => (hg h).elim⟩

def generators (unram : T.Unramified) (anchors : T.Anchored) : Generators T where
  a p := (T.each unram anchors p).choose
  initialP := (T.each unram anchors 797).choose_spec.1 rfl
  initialQ := (T.each unram anchors 1181).choose_spec.2.1 rfl
  norm p h := ((T.each unram anchors p).choose_spec.2.2 h).1
  mark p h := ((T.each unram anchors p).choose_spec.2.2 h).2

end Fixed
#print axioms Fixed.generators
end
end Seven.Tower.SignAction
