import Tower.SeedClass

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes Seven.Tower.Primes.Data Seven.Descent.FirstPair NumberField
noncomputable section
variable {N : IntermediateField ℚ L} {T : Fixed N}

/-- Inputs for individual marked generators, with no simultaneous
prescription or symmetry condition. -/
structure Generators (T : Fixed N) where
  a : ℕ → 𝓞 K
  initialP : a 797 = gammaP
  initialQ : a 1181 = gammaQ
  norm : ∀ p, T.good p → Algebra.norm ℚ (a p).val = (p:ℚ)^2
  mark : ∀ p, T.good p → ∃ v : Above N p, v.ord (T.incl (a p).val) = 1

namespace Generators
variable (A : Generators T) [IsGalois ℚ N]
include A

theorem both_seeds : cross (A.a 797) 1181 = true ∧ cross (A.a 1181) 797 = true := by
  obtain ⟨P,hP⟩ := T.atSeed false
  obtain ⟨Q,hQ⟩ := T.atSeed true
  change AtPrime N 797 P _ at hP
  change AtPrime N 1181 Q _ at hQ
  have hp : T.good 797 := T.seed_good false
  have hq : T.good 1181 := T.seed_good true
  constructor
  · rw [intrinsic T.incl (T.frob true) T.inside (T.flip true) (T.invol true) hQ hq.1
      ⟨590,rfl⟩ hp.1 (by decide) _ (A.norm _ hp),A.initialP]
    exact seedQ _ hQ.1 (by exact_mod_cast (show ((1181:ℕ):O) ∈ Q from hQ.2.1))
  · rw [intrinsic T.incl (T.frob false) T.inside (T.flip false) (T.invol false) hP hp.1
      ⟨398,rfl⟩ hq.1 (by decide) _ (A.norm _ hq),A.initialQ]
    exact seedP _ hP.1 (by exact_mod_cast (show ((797:ℕ):O) ∈ P from hP.2.1))

theorem fresh [FiniteDimensional ℚ N] (ch : Chebotarev)
    (s : Finset ℕ) (good : ∀ i ∈ s, T.good i) (c : Bool) (want : ℕ → Bool) :
    ∃ p, T.good p ∧ side p = c ∧ ∀ i ∈ s, i < p ∧ cross (A.a i) p = want i := by
  let σ := T.frob c
  let f (i : s) := T.incl (A.a i.val).val
  have ok (i : s) := good i.val i.property
  have prime (i : s) := (ok i).1
  have nm (i : s) := A.norm _ (ok i)
  have priv : Separating N (fun i : s => f i * σ (f i)) :=
    private_support T.incl T.inside σ (T.flip c) (fun i : s => i.val) prime Subtype.val_injective
      (fun i => (A.a i.val).val) (fun i => (A.a i.val).property) nm (fun i => A.mark _ (ok i))
  choose r hr using fun i : s => radical (value T.incl (A.a i.val))
  have sq (i : s) : (r i).val ^ 2 = f i := congrArg Subtype.val (hr i)
  have mem (i : s) : (r i).val ^ 2 ∈ N := by rw [sq]; exact T.inside _
  have ne (i : s) : (r i).val ≠ 0 := by
    intro h
    have h0 : f i = 0 := by rw [← sq,h];norm_num
    have e := four_norm T.incl σ (T.flip c) _ _ (nm i)
    unfold f at h0
    rw [h0,zero_mul,zero_mul] at e
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (prime i).ne_zero : (i.val:L) ≠ 0) e.symm
  have inv (i : s) : σ (σ ((r i).val ^ 2)) = (r i).val ^ 2 := by rw [sq]; exact T.invol c _
  have sep : Separating N (fun i => (r i).val ^ 2 * σ ((r i).val ^ 2)) := by
    simp only [sq]; exact priv
  obtain ⟨p,P,hp,hb,atP,bits⟩ := prescribe_euler ch σ r mem ne (fun i => closed σ (mem i))
    inv sep (fun i => want i.val) (max 85121 (s.sup id))
  have large := (max_lt_iff.mp hb).1
  have oc := T.side_of_frob hp large atP
  have ex : ∃ P, AtPrime N p P (T.frob (side p)) := by rw [oc]; exact ⟨P,atP⟩
  refine ⟨p,⟨hp,Or.inr (Or.inr large),ex⟩,oc,fun i hi => ?_⟩
  have lt : i < p := lt_of_le_of_lt (Finset.le_sup (f := id) hi) (max_lt_iff.mp hb).2
  have odd : Odd p := hp.odd_of_ne_two (by omega)
  have h := good i hi
  have e := bits odd ⟨i,hi⟩
  rw [hr] at e
  refine ⟨lt,?_⟩
  rw [intrinsic T.incl σ T.inside (T.flip c) (T.invol c) atP hp odd h.1 lt.ne _ (A.norm i h)]
  exact e (unit_at T.incl σ hp (by omega) h.1 lt.ne atP (T.flip c) _ (A.norm i h))

end Generators
#print axioms Generators.fresh
end
end Seven.Tower.SignAction
