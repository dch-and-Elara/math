import Tower.NormSteps
import Descent.GlobalCurve

namespace Seven.Tower.Norm
open Primes Finset
noncomputable section

variable (D : Data)

def integralPacket (s : Finset ℕ) : ℕ := ∏ i ∈ s, D.P i * D.Q i

theorem integralPacket_cast (s : Finset ℕ) : (integralPacket D s : ℚ) = packet D s := by
  simp [integralPacket,packet,Data.radicand]

theorem integralPacket_pos (s : Finset ℕ) : 0 < integralPacket D s :=
  Finset.prod_pos (fun i _ => Nat.mul_pos (D.prP i).pos (D.prQ i).pos)

theorem earlier_unit {j k : ℕ} {s : Finset ℕ} (hk : k ≤ 2*j+1)
    (future : ∀ i ∈ s, j < i) : ¬ D.seq k ∣ integralPacket D s := by
  have hp := D.prime _ (D.ok k).1
  classical
  intro hd
  obtain ⟨i,hi,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have lt := future i hi
  rcases hp.dvd_mul.mp hd with h | h
  · exact (D.increasing (show k < 2*i by omega)).ne
      (((Nat.dvd_prime (D.prP i)).mp h).resolve_left hp.ne_one)
  · exact (D.increasing (show k < 2*i+1 by omega)).ne
      (((Nat.dvd_prime (D.prQ i)).mp h).resolve_left hp.ne_one)

/-- The monic quintic for the actual remaining packet is separable at
both fresh primes. This checks the arithmetic hypothesis for the smooth
reduction theorem, before constructing any point-group maps. -/
theorem fresh_separable {j k : ℕ} {s : Finset ℕ} (hk : k = 2*j ∨ k = 2*j+1)
    (future : ∀ i ∈ s, j < i) :
    (letI : Fact (D.seq k).Prime := ⟨D.prime _ (D.ok k).1⟩
     Seven.Descent.Global.monicQuintic .J ((integralPacket D s : ℤ) : ZMod (D.seq k))).Separable := by
  have hp := D.prime _ (D.ok k).1
  let _ : Fact (D.seq k).Prime := ⟨hp⟩
  have high : 797 ≤ D.seq k := D.zero ▸ D.increasing.monotone (Nat.zero_le k)
  have old : ¬ D.seq k ∣ (2*3*11*71 : ℕ) := by
    intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact (not_le_of_gt (by omega : 2*3*11 < D.seq k)) (Nat.le_of_dvd (by decide) h)
    · exact (not_le_of_gt (by omega : 71 < D.seq k)) (Nat.le_of_dvd (by decide) h)
  have he := Seven.Descent.Global.monic_good .J (integralPacket D s : ℤ) hp
    (by
      intro hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact old h
      · exact earlier_unit D (by omega : k ≤ 2*j+1) future (by simpa using h))
  exact he.2

end
#print axioms fresh_separable
end Seven.Tower.Norm
