import Tower.RationalSymbols
import Tower.DiagonalControl

namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data
noncomputable section

variable {N : IntermediateField ℚ L} [FiniteDimensional ℚ N] [IsGalois ℚ N]

/-- Hypotheses on the fixed normal field and the real/dyadic factors.
There are no data for pairs of new primes or for choosing their signs. -/
structure FieldInputs (N : IntermediateField ℚ L) [FiniteDimensional ℚ N] [IsGalois ℚ N] where
  incl : K →ₐ[ℚ] L
  inside : ∀ x, incl x ∈ N
  cyclo : ∃ z : O, IsPrimitiveRoot z 19 ∧ z.val ∈ N
  r33 : ∃ z : O, z.val ∈ N ∧ z^2 = 33
  thetaRoot : ∃ r : O, r.val ∈ N ∧ r^2 = value incl theta
  places : Finset LocalSymbol
  unramified : ∀ p : ℕ, Nat.Prime p → (p = 797 ∨ p = 1181 ∨ 85121 < p) →
    ∀ P : Ideal O, P.IsPrime → (p:O) ∈ P → (p:𝓞 N) ∉ (P.comap (absMap N))^2
  ray : ∀ D : SeedInput N, D.incl = incl → D.fixed.RayLaw places
  symbols : ProductLaw places

theorem system (B : FieldInputs N) (ch : Chebotarev) :
    ∃ (F : Seven.Tower.Primes.Data) (a : ℕ → 𝓞 K),
      F.side = side ∧ F.edge = (fun p => cross (a p)) ∧
      a 797 = gammaP ∧ a 1181 = gammaQ ∧ ¬ F.good 85121 ∧
      (∀ p, F.good p → Norm.Signs p ∧
        Algebra.norm ℚ (a p).val = (p:ℚ)^2 ∧
        (principal (a p)).IsPrime ∧ (p:𝓞 K) ∈ principal (a p) ∧
        Ideal.absNorm (principal (a p)) = p^2 ∧
        SquareAt (principal (a p)) theta ∧
        (∀ V ∈ B.places, V.same (a p) (initial (side p))) ∧
        ∀ (x : 𝓞 K), (∃ r : O, r.val ∈ N ∧ r^2 = value B.incl x) →
          ¬(p:ℤ) ∣ Algebra.norm ℤ x → ¬(seed (side p):ℤ) ∣ Algebra.norm ℤ x →
          nonsquare (principal (a p)) x = nonsquare (principal (initial (side p))) x) ∧
      (∀ i j, cross (a (F.P i)) (F.Q j) = decide (i ≤ j)) := by
  obtain ⟨D,hd⟩ := start N B.incl B.inside B.cyclo
  have u : D.fixed.Unramified := fun p hp => B.unramified p hp.1 hp.2.1
  let S := B.places
  have ray := B.ray D hd
  choose x hx using D.fixed.tune u D.anchored ray
  have px (p : ℕ) (h : D.fixed.good p) := ((hx p).2.2 h).1
  have g (p : ℕ) (h : D.fixed.good p) := D.fixed.realize u h (px p h)
  let A : Generators D.fixed := ⟨x,(hx _).1 rfl,(hx _).2.1 rfl,
    fun p h => (g p h).1,fun p h => (g p h).2⟩
  have recp : Nonempty (Reciprocity A) := by
    refine ⟨⟨S,?_,?_⟩⟩
    · intro p hp V hV
      have e : A.a (seed (side p)) = initial (side p) := by
        cases side p
        · exact A.initialP
        · exact A.initialQ
      rw [e]
      exact ((hx p).2.2 hp).2 V hV
    · intro p q hp hq
      by_cases h : p = q
      · subst q
        obtain ⟨hi,ho,hd'⟩ := D.fixed.raw hp (px p hp)
        rw [B.symbols.diag (A.a p) p hp.1 (D.fixed.good_big hp) hi ho hd']
        simp
      · exact D.fixed.hilbert B.symbols hp hq h (px p hp) (px q hq) (A.norm p hp) (A.norm q hq)
  obtain ⟨R⟩ := recp
  let F := R.data ch
  refine ⟨F,x,rfl,rfl,A.initialP,A.initialQ,R.avoid ch,?_,F.above⟩
  intro p hp
  have h : D.fixed.good p := hp
  obtain ⟨hi,ho,hdeg⟩ := D.fixed.raw h (px p h)
  obtain ⟨P,ha,he⟩ := px p h
  have incl : D.fixed.incl = B.incl := hd
  have tm : D.fixed.HasRoot theta := by unfold Fixed.HasRoot;rw [incl];exact B.thetaRoot
  refine ⟨D.fixed.signs B.r33 h,(g p h).1,hi,ho,hdeg,?_,((hx p).2.2 h).2,?_⟩
  · rw [← he];exact D.fixed.marked D.anchored tm h ha
  · intro y yr np ns
    rw [← he]
    exact D.fixed.old_symbol D.anchored h ha (by unfold Fixed.HasRoot;rw [incl];exact yr) np ns

#print axioms system
end
end Seven.Tower.SignAction
