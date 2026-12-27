import Tower.PacketBridge

namespace Seven.Tower.Curves
open Seven.Tower.Uniform Seven.Tower.Primes Seven.Tower.PacketBridge
noncomputable section

variable {u v : Bool} {n : ℕ} {f : Index n → ℕ}

theorem once (b : Batch (oldPlaces u v) f) (i : Index n)
    {d : ℤ} (e : d.natAbs = (baseTwist u v).natAbs * ∏ j, f j) :
    (f i:ℤ) ∣ d ∧ ¬ (f i:ℤ)^2 ∣ d := by
  classical
  have hp := b.prime i
  have other (s : Finset (Index n)) (hs : i ∉ s) : ¬ f i ∣ ∏ j ∈ s, f j := by
    induction s using Finset.induction_on with
    | empty => simpa using hp.ne_one
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,hp.dvd_mul]
      rintro (h | h)
      · have eq := ((Nat.dvd_prime (b.prime j)).mp h).resolve_left hp.ne_one
        exact hs (Finset.mem_insert.mpr (.inl (b.inj eq)))
      · exact ih (fun h => hs (Finset.mem_insert_of_mem h)) h
  have old : ¬ f i ∣ (baseTwist u v).natAbs :=
    fun h => oldPlaces_away u v _ hp (b.fresh i) (h.trans (dvd_mul_left _ _))
  have hn := other (Finset.univ.erase i) (Finset.notMem_erase _ _)
  rw [← Nat.cast_pow,← Int.dvd_natAbs,Int.natCast_dvd_natCast,← Int.dvd_natAbs,
    Int.natCast_dvd_natCast,e,← Finset.mul_prod_erase _ f (Finset.mem_univ i),mul_left_comm,
    pow_two,Nat.mul_dvd_mul_iff_left hp.pos]
  exact ⟨dvd_mul_right _ _,fun h => (not_or.mpr ⟨old,hn⟩) (hp.dvd_mul.mp h)⟩

theorem selected_once {D : Data} {S : Finset ℕ} (hs : S.Nonempty)
    (b : Batch (oldPlaces u v) (family D (selection S hs))) (i : Index (S.card-1+1)) :
    let p := family D (selection S hs) i
    (p:ℤ) ∣ twist D S u v ∧ ¬ (p:ℤ)^2 ∣ twist D S u v :=
  once b i (twist_abs D S hs u v)

end
#print axioms selected_once
end Seven.Tower.Curves
