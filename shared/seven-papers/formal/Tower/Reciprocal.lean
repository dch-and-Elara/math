import Tower.Unlimited

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes Seven.Tower.Primes.Data Seven.Descent.FirstPair NumberField
noncomputable section
variable {N : IntermediateField ℚ L} {T : Fixed N}

/-- Local squareclass equivalence at a real or dyadic completion. -/
structure LocalSymbol where
  C : Type
  field : Field C
  emb : K →+* C
  value : C → C → Bool
  inv : ∀ x y u v, u ≠ 0 → v ≠ 0 → value (x*u^2) (y*v^2) = value x y
attribute [instance] LocalSymbol.field

def LocalSymbol.same (V : LocalSymbol) (x y : 𝓞 K) : Prop :=
  ∃ u : V.C, u ≠ 0 ∧ V.emb x.val = V.emb y.val * u^2

def LocalSymbol.atPair (V : LocalSymbol) (x y : 𝓞 K) :=
  V.value (V.emb x.val) (V.emb y.val)

lemma LocalSymbol.change (V : LocalSymbol) {x x' y y' : 𝓞 K}
    (h : V.same x x') (g : V.same y y') : V.atPair x y = V.atPair x' y' := by
  obtain ⟨u,nu,hu⟩ := h
  obtain ⟨v,nv,hv⟩ := g
  unfold atPair
  rw [hu,hv,V.inv _ _ _ _ nu nv]

/-- These two inputs distinguish the ray-class condition from
reciprocity. No vanishing of the old product is assumed. -/
structure Reciprocity (A : Generators T) where
  places : Finset LocalSymbol
  old : ∀ p, T.good p → ∀ V ∈ places, V.same (A.a p) (A.a (seed (side p)))
  formula : ∀ p q, T.good p → T.good q →
    (cross (A.a p) q ^^ cross (A.a q) p) =
      ((places.filter fun V => V.atPair (A.a p) (A.a q)).card % 2 == 1)

namespace Reciprocity
variable [IsGalois ℚ N] {A : Generators T} (R : Reciprocity A)
include R

theorem symmetric (p q : ℕ) (hp : T.good p) (hq : T.good q) :
    cross (A.a p) q = cross (A.a q) p := by
  have same : R.places.filter (fun V => V.atPair (A.a p) (A.a q)) =
      R.places.filter (fun V => V.atPair (A.a (seed (side p))) (A.a (seed (side q)))) := by
    apply Finset.filter_congr
    intro V hV
    rw [V.change (R.old p hp V hV) (R.old q hq V hV)]
  have e := R.formula p q hp hq
  rw [same,← R.formula _ _ (T.seed_good _) (T.seed_good _)] at e
  have y : (cross (A.a p) q ^^ cross (A.a q) p) = false := by
    rw [e]
    cases side p <;> cases side q <;> simp [seed,A.both_seeds.1,A.both_seeds.2]
  simpa using y

def data [FiniteDimensional ℚ N] (ch : Chebotarev) : Data where
  good := T.good
  side := side
  edge i j := cross (A.a i) j
  prime _ h := h.1
  symm i j hi hj _ := R.symmetric i j hi hj
  p0 := ⟨T.seed_good false,rfl⟩
  q0 := ⟨T.seed_good true,rfl⟩
  seed := A.both_seeds.1
  lift s hs c := by
    refine ⟨fun _ => false,fun u _ => ?_⟩
    simpa using A.fresh ch s hs c (fun i => (flip (u i)).1)

theorem avoid [FiniteDimensional ℚ N] (ch : Chebotarev) : ¬ (R.data ch).good 85121 := by
  intro h
  have e := (show T.good 85121 from h).2.1
  omega

theorem infinite_pairs [FiniteDimensional ℚ N] (ch : Chebotarev) :
    ∃ P Q : ℕ → ℕ, P 0 = 797 ∧ Q 0 = 1181 ∧
      (∀ i, T.good (P i) ∧ T.good (Q i) ∧ P i < Q i ∧ Q i < P (i+1)) ∧
      (∀ i j, cross (A.a (P i)) (Q j) = decide (i ≤ j)) ∧
      (∀ i j, cross (A.a (Q j)) (P i) = decide (i ≤ j)) ∧
      (∀ i j, i < j → cross (A.a (P i)) (P j) = false ∧
        cross (A.a (Q i)) (Q j) = false) := by
  let D := R.data ch
  refine ⟨D.P,D.Q,D.zero,D.one,fun i => ?_,D.above,fun i j => ?_,D.same⟩
  · exact ⟨(D.ok _).1,(D.ok _).1,D.increasing (by omega),D.increasing (by omega)⟩
  · exact (R.symmetric (D.Q j) (D.P i) (D.ok _).1 (D.ok _).1).trans (D.above i j)

end Reciprocity
#print axioms Reciprocity.infinite_pairs
end
end Seven.Tower.SignAction
