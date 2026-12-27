import Tower.PrimeTheorem
namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data
noncomputable section
variable {N : IntermediateField ℚ L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
namespace Fixed
variable (T : Fixed N)

def HasRoot (x : 𝓞 K) := ∃ r : O, r.val ∈ N ∧ r^2 = value T.incl x

lemma norm_unit {x : 𝓞 K} {p : ℕ} {P : Ideal O} {c : Bool}
    (hp : T.good p) (h : AtPrime N p P (T.frob c))
    (nd : ¬(p:ℤ) ∣ Algebra.norm ℤ x) : value T.incl x ∉ P := by
  intro e
  have hn := (prime_int hp.1 h.1 h.2.1 (Algebra.norm ℤ x)).mp
  apply nd
  apply hn
  rw [← norm_int T.incl _ (T.flip c)]
  exact P.mul_mem_right _ (P.mul_mem_right _ e)

/-- Every old squareclass included in the fixed extension has the same
character at all relative degree-two places of its seed type. -/
theorem symbol {x : 𝓞 K} {p : ℕ} {P : Ideal O} {c : Bool} {r : O}
    (hp : T.good p) (h : AtPrime N p P (T.frob c))
    (nd : ¬(p:ℤ) ∣ Algebra.norm ℤ x)
    (mem : r.val ∈ N) (sq : r^2 = value T.incl x) :
    nonsquare (T.contracted P) x = fixedSign (T.frob c) r.val := by
  have big := T.good_big hp
  have h2 : (2:O) ∉ P := by simpa using nonzero hp.1 h.1 h.2.1 Nat.prime_two (by omega)
  have unit := T.norm_unit hp h nd
  have un : 2*r^2 ∉ P := by rw [sq];exact fun e => unit ((h.1.mem_or_mem e).resolve_left h2)
  have sq' : r.val^2 = T.incl x.val := congrArg Subtype.val sq
  have inv : T.frob c (T.frob c (r.val^2)) = r.val^2 := by rw [sq',T.invol]
  have pr := h.1
  have hi : (T.contracted P).IsPrime := Ideal.comap_isPrime _ _
  have over : (p:𝓞 K) ∈ T.contracted P := by
    rw [contracted,Ideal.mem_comap,map_natCast]; exact h.2.1
  rw [← euler_eq h mem (closed _ mem) inv (hp.1.odd_of_ne_two (by omega)) un,sq]
  unfold nonsquare euler
  apply decide_eq_decide.mpr
  apply not_congr
  rw [finite_euler hp.1 big hi over (T.degree h hp.1 big) x unit,
    contracted,Ideal.mem_comap,map_sub,map_pow,map_one,← Ideal.Quotient.eq,map_pow,map_one]
  rfl

theorem old_symbol (anchors : T.Anchored) {x : 𝓞 K} {p : ℕ} {P : Ideal O} {c : Bool}
    (hp : T.good p) (h : AtPrime N p P (T.frob c)) (root : T.HasRoot x)
    (nd : ¬(p:ℤ) ∣ Algebra.norm ℤ x) (ns : ¬(seed c:ℤ) ∣ Algebra.norm ℤ x) :
    nonsquare (T.contracted P) x = nonsquare (principal (initial c)) x := by
  obtain ⟨r,mem,sq⟩ := root
  obtain ⟨Q,b,hb⟩ := anchors c
  rw [← hb,T.symbol hp h nd mem sq,T.symbol (T.seed_good c) b ns mem sq]

lemma theta_unit {p : ℕ} (hp : T.good p) : ¬(p:ℤ) ∣ Algebra.norm ℤ theta := by
  have large := hp.2.1
  have e : Algebra.norm ℤ theta = 297 := by
    apply (Int.cast_injective (α := ℚ))
    rw [Algebra.coe_norm_int,norm_theta]
    norm_num
  rw [e]
  intro h
  have := Int.le_of_dvd (by decide : (0:ℤ)<297) h
  omega

theorem marked (anchors : T.Anchored) (root : T.HasRoot theta)
    {p : ℕ} {P : Ideal O} {c : Bool} (hp : T.good p) (h : AtPrime N p P (T.frob c)) :
    SquareAt (T.contracted P) theta := by
  have e := T.old_symbol anchors hp h root (T.theta_unit hp) (T.theta_unit (T.seed_good c))
  have hs : SquareAt (principal (initial c)) theta := by
    cases c
    · exact theta_marks.1
    · exact theta_marks.2.2.1
  simpa [nonsquare,hs] using e

end Fixed
#print axioms Fixed.old_symbol
#print axioms Fixed.marked
end
end Seven.Tower.SignAction
