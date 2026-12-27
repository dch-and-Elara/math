import Tower.UniformMarkedRoots
import Tower.UniformSystemCompletion

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField
noncomputable section

/-- The one- and two-factor forms of completion base change for a
number field. The factor maps extend its specified global embeddings. -/
structure CompletionDecompositionTheorem : Prop where
  single : ∀ {a p} [Fact p.Prime] (Q : FreshFactor a p),
    (∀ I : Ideal (O a), I.IsPrime → (p : O a) ∈ I → I = ideal Q.place.g) →
    Nonempty (let _ := Q.fieldAlgebra; CompletionTensor p Q.place.embed)
  pair : ∀ {a p} [Fact p.Prime] (Q R : FreshFactor a p),
    ideal Q.place.g ≠ ideal R.place.g →
    (∀ I : Ideal (O a), I.IsPrime → (p : O a) ∈ I →
      I = ideal Q.place.g ∨ I = ideal R.place.g) →
    Nonempty (let _ := Q.fieldAlgebra; let _ := R.fieldAlgebra
      CompletionTensor p (fun x : K a => (Q.place.embed x,R.place.embed x)))

/-- Local arithmetic of finite unramified extensions, independently of
the twist, Jacobian, and Kummer image. -/
structure CompletionArithmetic : Prop where
  decomposition : CompletionDecompositionTheorem
  norm : UnramifiedNormTheorem
  classify : UnramifiedQuadraticClassification

namespace CompletionArithmetic
variable (A : CompletionArithmetic) {B : Built} (F : FullPrimeFamily B)

def norms : FamilyNorms F :=
  FamilyNorms.ofUnramified F A.norm
    (fun p hp => by
      let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
      exact Classical.choice (A.decomposition.single (inertFactor F hp) (inert_primes_above F hp)))
    (fun p hp => by
      let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
      exact Classical.choice (A.decomposition.pair (markedFactor F hp) (otherFactor F hp)
      (split_primes_distinct F hp) (split_primes_above F hp)))

def quadratic (p : ℕ) (hp : F.family.D.good p) :
    let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
    let _ := (markedFactor F hp).integerAlgebra
    let _ := (otherFactor F hp).integerAlgebra
    UnramifiedQuadraticIntegers (markedFactor F hp) (otherFactor F hp) := by
  let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
  let N := A.norms F p hp
  exact Classical.choice (A.classify (markedFactor F hp) (otherFactor F hp)
    N.marked.rank N.other.rank (marked_factor_card F hp) (other_factor_card F hp))

def roots (p : ℕ) (hp : F.family.D.good p) : MarkedRoots F hp := by
  let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
  exact PrimeNorms.markedRoots F hp (A.norms F p hp) (A.quadratic F p hp)

end CompletionArithmetic

#print axioms CompletionArithmetic.norms
#print axioms CompletionArithmetic.roots
end
end Seven.Tower.Uniform

