import Lean.Elab.Tactic.Omega

/-! Natural-number consequences of the meet inequality. -/

namespace SS3

private theorem lattice_bound {i k p j u v r s m t : Nat} (hp : 0 < p)
    (hmul : i * k = p * j) (hmeet : i * s + p * r ≤ i * u + p * v)
    (hu : u ≤ m * p) (hv : v ≤ t * j) (hs : t * k ≤ s) : r ≤ m * i := by
  have hv' : p * v ≤ t * (p * j) := by
    rw [Nat.mul_left_comm t p j]
    exact Nat.mul_le_mul_left p hv
  have hs' : t * (p * j) ≤ i * s := by
    rw [← hmul, Nat.mul_left_comm t i k]
    exact Nat.mul_le_mul_left i hs
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    p * r ≤ i * u := by omega
    _ ≤ i * (m * p) := Nat.mul_le_mul_left i hu
    _ = p * (m * i) := by rw [Nat.mul_left_comm i m p, Nat.mul_comm i p, Nat.mul_left_comm m p i]

theorem lattice_low_low (i k p j u v r s : Nat) (hp : 0 < p)
    (hmul : i * k = p * j) (hmeet : i * s + p * r ≤ i * u + p * v)
    (hu : u ≤ p) (hv : v ≤ j) (hs : k ≤ s) : r ≤ i := by
  simpa only [Nat.one_mul] using lattice_bound (m := 1) (t := 1) hp hmul hmeet
    (by simpa only [Nat.one_mul] using hu) (by simpa only [Nat.one_mul] using hv)
    (by simpa only [Nat.one_mul] using hs)

theorem lattice_low_high (i k p j u v r s : Nat) (hp : 0 < p)
    (hmul : i * k = p * j) (hmeet : i * s + p * r ≤ i * u + p * v)
    (hu : u ≤ 2 * p) (hv : v ≤ j) (hs : k ≤ s) : r ≤ 2 * i :=
  lattice_bound (m := 2) (t := 1) hp hmul hmeet hu
    (by simpa only [Nat.one_mul] using hv) (by simpa only [Nat.one_mul] using hs)

theorem lattice_high_high (i k p j u v r s : Nat) (hp : 0 < p)
    (hmul : i * k = p * j) (hmeet : i * s + p * r ≤ i * u + p * v)
    (hu : u ≤ 2 * p) (hv : v ≤ 2 * j) (hs : 2 * k ≤ s) : r ≤ 2 * i :=
  lattice_bound (m := 2) (t := 2) hp hmul hmeet hu hv hs

end SS3
