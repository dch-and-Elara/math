import Tower.UniformCompletionRows

namespace Seven.Tower.Uniform
open Seven.Descent.Global
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def localSquareNorm : Sq L →* Sq K :=
  QuotientGroup.lift (powMonoidHom (α := Lˣ) 2).range
    ((quotient K).comp (Units.map (Algebra.norm K (S := L)))) (by
    rintro _ ⟨u,rfl⟩
    rw [MonoidHom.mem_ker,show (powMonoidHom (α := Lˣ) 2) u = u^2 from rfl,map_pow,sq,sq_id])

lemma localSquareNorm_val (u : Lˣ) :
    localSquareNorm (K := K) (quotient L u) = quotient K (Units.map (Algebra.norm K) u) := rfl

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra R S]

variable {F E : Type*} [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]
  (ρ : R →+* F) (σ : S →+* E)

def reductionSign (ρ : R →+* F) : Rˣ →* Sign :=
  (residueSign F).comp (Units.map ρ.toMonoidHom)

/-- The ordinary field norm, computed on a common uniformizer and on
integral units. The residue hypothesis concerns the actual algebraic
norm, before passing to squareclasses or characters. -/
theorem normalized_norm_sign {t : R} {π : S} (ht : Irreducible t) (hπ : Irreducible π)
    (oddF : ringChar F ≠ 2) (oddE : ringChar E ≠ 2)
    (uniformizer : Algebra.norm K (algebraMap S L π) = (algebraMap R K t)^Module.finrank K L)
    (integral : ∀ u : Sˣ, Algebra.norm K (algebraMap S L u.val) =
      algebraMap R K ((Algebra.norm R) u.val))
    (reduce : ∀ u : Sˣ, ρ ((Algebra.norm R) u.val) = (Algebra.norm F) (σ u.val))
    (x : Sq L) :
    (squareCoordinates ht (reductionSign ρ) (localSquareNorm (K := K) x)).2 =
      (squareCoordinates hπ (reductionSign σ) x).2 := by
  obtain ⟨x,rfl⟩ := quotient_sq_surjective L x
  obtain ⟨⟨u,n⟩,rfl⟩ := assemble_surjective (K := L) hπ x
  let v := Units.map (Algebra.norm R (S := S)) u
  let N := Units.map (Algebra.norm K (S := L))
  have nunit : N (Units.map (algebraMap S L).toMonoidHom u) = Units.map (algebraMap R K).toMonoidHom v :=
    Units.ext (integral u)
  have np : N (uniformizerUnit (K := L) hπ) = (uniformizerUnit (K := K) ht)^Module.finrank K L := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact uniformizer
  have eq : N (assemble hπ (u,n)) =
      assemble ht (v,Multiplicative.ofAdd ((Module.finrank K L : ℤ) * n.toAdd)) := by
    change N (Units.map (algebraMap S L).toMonoidHom u * (uniformizerUnit hπ)^n.toAdd) = _
    rw [map_mul,map_zpow,nunit,np,← zpow_natCast,← zpow_mul]
    rfl
  rw [localSquareNorm_val,eq]
  change (unitCoordinates ht (reductionSign ρ) (assemble ht _)).2 =
    (unitCoordinates hπ (reductionSign σ) (assemble hπ _)).2
  change reductionSign ρ ((normalize ht (assemble ht _)).1) =
    reductionSign σ ((normalize hπ (assemble hπ (u,Multiplicative.ofAdd n.toAdd))).1)
  rw [normalize_apply,normalize_apply]
  have eq' : Units.map ρ.toMonoidHom v = Units.map (Algebra.norm F (S := E)) (Units.map σ.toMonoidHom u) :=
    Units.ext (reduce u)
  change residueSign F (Units.map ρ.toMonoidHom v) = _
  rw [eq']
  exact residue_norm_sign oddF oddE (Units.map σ.toMonoidHom u)

#print axioms normalized_norm_sign
end
end Seven.Tower.Uniform
