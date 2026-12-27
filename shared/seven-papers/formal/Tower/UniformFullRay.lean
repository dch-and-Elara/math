import Tower.FixedField
import Tower.UniformFrobenius

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.FirstPair NumberField Seven.Tower.SignAction
open Seven.Tower.Primes Seven.Tower.FixedField
noncomputable section

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]

lemma old_divides_conductor {p : ℕ} (hp : p ∈ oldSupport) : p ∣ modulus := by
  simp only [oldSupport,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma ray_representative {B : FieldInputs N} (T : SeedInput N) (incl₀ : T.incl = B.incl)
    (R : NarrowRayField B.incl modulus) (inside : R.field ≤ N)
    (charts : HasRayCharts B.places) (unram : T.fixed.Unramified) (p : ℕ) :
    ∃ x : Global.O .B, T.fixed.admissible p x B.places ∧
      (T.fixed.good p → RayCongruent modulus x (initial (side p))) := by
  have reflRay (x : 𝓞 K) : RayCongruent modulus x x := by
    refine ⟨fun φ => ⟨1,one_pos,(mul_one (φ x.val)).symm⟩,?_⟩
    intro I hi _
    exact ⟨0,1,hi.one_notMem,by simp⟩
  by_cases hp : p = 797
  · subst p
    have e : initial (side 797) = gammaP := rfl
    exact ⟨gammaP,⟨fun _ => rfl,fun h => (by omega : False).elim,
      fun _ => ⟨T.anchored false,fun V _ => ⟨1,one_ne_zero,by rw [e]; simp⟩⟩⟩,
      fun _ => by rw [e]; exact reflRay gammaP⟩
  by_cases hq : p = 1181
  · subst p
    have e : initial (side 1181) = gammaQ := rfl
    exact ⟨gammaQ,⟨fun h => (hp h).elim,fun _ => rfl,
      fun _ => ⟨T.anchored true,fun V _ => ⟨1,one_ne_zero,by rw [e]; simp⟩⟩⟩,
      fun _ => by rw [e]; exact reflRay gammaQ⟩
  by_cases good : T.fixed.good p
  · obtain ⟨P,hP⟩ := good.2.2
    obtain ⟨Q,hQ,eqQ⟩ := T.anchored (side p)
    let M := T.fixed.takePlace unram good hP
    obtain ⟨x,eqP⟩ := M.generator
    have inc : T.fixed.incl = B.incl := incl₀
    have eq (I : Ideal IntClosure) : T.fixed.contracted I = I.comap (integerMap B.incl) := by
      rw [Fixed.contracted,inc]
      rfl
    have down {I : Ideal IntClosure} (h : T.fixed.Relative I (T.fixed.frob (side p) * T.fixed.frob (side p))) :
        RayFrobenius B.incl R.field I (T.fixed.frob (side p) * T.fixed.frob (side p)) := by
      refine ⟨h.1,fun a ha => ?_⟩
      simpa only [← eq] using h.2 a (inside ha)
    have seedGood := T.fixed.seed_good (side p)
    obtain ⟨u,hu⟩ := R.principal_kernel P Q _ x (initial (side p)) p (seed (side p))
      good.1 seedGood.1 (prime_not_dvd_modulus good.1 good.2.1)
      (prime_not_dvd_modulus seedGood.1 seedGood.2.1) hP.2.1 hQ.2.1
      (by intro y; rw [← inc]; exact T.fixed.invol (side p) y)
      (down (T.fixed.relative good hP)) (down (T.fixed.relative seedGood hQ))
      ((eq P).symm.trans eqP) ((eq Q).symm.trans eqQ)
    have present : T.fixed.Presents p (u.val*x) := by
      refine ⟨P,hP,?_⟩
      rw [principal,Ideal.span_singleton_mul_left_unit u.isUnit]
      exact eqP
    have nz : (u.val*x).val ≠ 0 := by
      intro he
      have n := (T.fixed.realize unram good present).1
      rw [he,Algebra.norm_zero] at n
      exact (pow_ne_zero 2 (Nat.cast_ne_zero.mpr good.1.ne_zero : (p:ℚ) ≠ 0)) n.symm
    exact ⟨_,⟨fun e => (hp e).elim,fun e => (hq e).elim,fun _ =>
      ⟨present,fun V hV => (rayCongruent_local charts eight_dvd_modulus hu V hV).square nz⟩⟩,
      fun _ => hu⟩
  · exact ⟨1,⟨fun e => (hp e).elim,fun e => (hq e).elim,fun h => (good h).elim⟩,
      fun h => (good h).elim⟩

structure FullPrimeFamily (B : Built) where
  family : PrimeFamily B.inputs
  residues : ∀ p, family.D.good p → p%modulus = seed (side p)%modulus
  congruent : ∀ p, family.D.good p → RayCongruent modulus (family.gen p) (initial (side p))

def chooseFullFamily (B : Built) (charts : HasRayCharts B.inputs.places) (ch : Chebotarev) :
    FullPrimeFamily B := by
  apply Classical.choice
  obtain ⟨T,inc⟩ := start B.field B.inputs.incl B.inputs.inside B.inputs.cyclo
  have unram : T.fixed.Unramified := fun p hp => B.inputs.unramified p hp.1 hp.2.1
  choose a ha using ray_representative T inc B.rayField B.ray_inside charts unram
  let chosen := assembleFamily B.inputs T inc a (fun p => (ha p).1) ch
  let z : SignAction.O :=
    ⟨cyclotomicRoot,IsIntegral.of_pow modulus_pos (cyclotomicRoot_primitive.pow_eq_one ▸ isIntegral_one)⟩
  have hz : IsPrimitiveRoot z modulus := by
    apply IsPrimitiveRoot.of_map_of_injective (f := IntClosure.val) _ Subtype.val_injective
    exact cyclotomicRoot_primitive
  exact ⟨⟨chosen.val,fun p hp => Fixed.conductor_residue T.fixed
    (chosen.property.2 ▸ hp) hz B.cyclotomic,fun p hp => by
      rw [chosen.property.1]
      exact (ha p).2 (chosen.property.2 ▸ hp)⟩⟩

theorem FullPrimeFamily.five {B : Built} (F : FullPrimeFamily B) (p : ℕ) (hp : F.family.D.good p) :
    letI : Fact p.Prime := ⟨F.family.D.prime p hp⟩
    legendreSym p (-1) = 1 ∧ legendreSym p 2 = -1 ∧ legendreSym p 3 = -1 ∧
    legendreSym p 11 = 1 ∧ legendreSym p 71 = 1 := by
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  exact five_symbols (F.residues p hp)

#print axioms chooseFullFamily
#print axioms FullPrimeFamily.five
end
end Seven.Tower.Uniform
