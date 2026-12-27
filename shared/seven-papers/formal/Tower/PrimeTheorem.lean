import Tower.RayChoice
namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data IsDedekindDomain
noncomputable section

/-- The real/dyadic part of Hilbert reciprocity for elements generating
distinct simple odd primes of degree two. The last clause is its diagonal
case, where -1 is a square in the odd residue field. -/
structure ProductLaw (S : Finset LocalSymbol) : Prop where
  off : ∀ (a b : 𝓞 K) (p q : ℕ), p.Prime → q.Prime → 3 < p → 3 < q → p ≠ q →
    (principal a).IsPrime → (principal b).IsPrime →
    (p:𝓞 K) ∈ principal a → (q:𝓞 K) ∈ principal b →
    Ideal.absNorm (principal a) = p^2 → Ideal.absNorm (principal b) = q^2 →
    (nonsquare (principal b) a ^^ nonsquare (principal a) b) =
      ((S.filter fun V => V.atPair a b).card % 2 == 1)
  diag : ∀ (a : 𝓞 K) (p : ℕ), p.Prime → 3 < p → (principal a).IsPrime →
    (p:𝓞 K) ∈ principal a → Ideal.absNorm (principal a) = p^2 →
      ((S.filter fun V => V.atPair a a).card % 2 == 1) = false

variable {N : IntermediateField ℚ L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
namespace Fixed
variable (T : Fixed N)

theorem raw {p : ℕ} {x : 𝓞 K} (hp : T.good p) (h : T.Presents p x) :
    (principal x).IsPrime ∧ (p:𝓞 K) ∈ principal x ∧ Ideal.absNorm (principal x) = p^2 := by
  obtain ⟨P,h,e⟩ := h
  have := h.1
  rw [← e]
  refine ⟨Ideal.comap_isPrime _ _,?_,T.degree h hp.1 (T.good_big hp)⟩
  rw [contracted,Ideal.mem_comap,map_natCast]
  exact h.2.1

theorem hilbert {S : Finset LocalSymbol} (law : ProductLaw S)
    {p q : ℕ} {x y : 𝓞 K} (hp : T.good p) (hq : T.good q) (diff : p ≠ q)
    (hx : T.Presents p x) (hy : T.Presents q y)
    (nx : Algebra.norm ℚ x.val = (p:ℚ)^2) (ny : Algebra.norm ℚ y.val = (q:ℚ)^2) :
    (cross x q ^^ cross y p) = ((S.filter fun V => V.atPair x y).card % 2 == 1) := by
  obtain ⟨ix,ox,dx⟩ := T.raw hp hx
  obtain ⟨iy,oy,dy⟩ := T.raw hq hy
  obtain ⟨P,ap,mx⟩ := hx
  obtain ⟨Q,aq,my⟩ := hy
  rw [T.cross_nonsq aq hq.1 (T.good_big hq) hp.1 diff x nx,
      T.cross_nonsq ap hp.1 (T.good_big hp) hq.1 diff.symm y ny,mx,my]
  exact law.off x y p q hp.1 hq.1 (T.good_big hp) (T.good_big hq) diff ix iy ox oy dx dy

theorem build (unram : T.Unramified) (anchors : T.Anchored) {S : Finset LocalSymbol}
    (ray : T.RayLaw S) (law : ProductLaw S) :
    ∃ A : Generators T, (∀ p, T.good p → T.Presents p (A.a p)) ∧ Nonempty (Reciprocity A) := by
  choose x hx using T.tune unram anchors ray
  have px (p : ℕ) (hp : T.good p) := ((hx p).2.2 hp).1
  have gen (p : ℕ) (hp : T.good p) := T.realize unram hp (px p hp)
  let A : Generators T := ⟨x,(hx 797).1 rfl,(hx 1181).2.1 rfl,
      fun p h => (gen p h).1,fun p h => (gen p h).2⟩
  refine ⟨A,px,⟨⟨S,?_,?_⟩⟩⟩
  · intro p hp V hV
    have e : A.a (seed (side p)) = initial (side p) := by
      cases side p
      · exact A.initialP
      · exact A.initialQ
    rw [e]
    exact ((hx p).2.2 hp).2 V hV
  · intro p q hp hq
    by_cases diff : p = q
    · subst q
      obtain ⟨hi,ho,hd⟩ := T.raw hp (px p hp)
      rw [law.diag (A.a p) p hp.1 (T.good_big hp) hi ho hd]
      simp
    · exact T.hilbert law hp hq diff (px p hp) (px q hq) (A.norm p hp) (A.norm q hq)

end Fixed

theorem prime_theorem (D : SeedInput N) (u : D.fixed.Unramified)
    {S : Finset LocalSymbol} (ray : D.fixed.RayLaw S) (law : ProductLaw S) (ch : Chebotarev) :
    ∃ (A : Generators D.fixed) (F : Seven.Tower.Primes.Data),
      (∀ p, F.good p ↔ D.fixed.good p) ∧ (∀ i j, F.edge i j = cross (A.a i) j) ∧
      (∀ p, F.good p → D.fixed.Presents p (A.a p)) ∧ (¬ F.good 85121) ∧
      (∀ i, F.P i < F.Q i ∧ F.Q i < F.P (i+1)) ∧
      (∀ i j, cross (A.a (F.P i)) (F.Q j) = decide (i ≤ j)) := by
  obtain ⟨A,h,⟨R⟩⟩ := D.fixed.build u D.anchored ray law
  let F := R.data ch
  exact ⟨A,F,fun _ => Iff.rfl,fun _ _ => rfl,h,R.avoid ch,
    fun i => ⟨F.increasing (by omega),F.increasing (by omega)⟩,F.above⟩

#print axioms prime_theorem
end
end Seven.Tower.SignAction
