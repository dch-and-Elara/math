import Article

namespace Check
open PhasePowers Finset Matrix
open scoped Classical
variable {I : Type} [Fintype I] {q : ℕ} {o : I} {H K : Mat I}
variable (a : 2≤q) (n : Fintype.card I=2*q)

example (a : 2≤q) (n : Fintype.card I=2*q) :
    (Torus o H ∧ ∀ k : ℕ,0<k → k<q →
      powers H k*(powers H k)ᴴ = (Fintype.card I:ℂ) • (1 : Matrix I I ℂ)) ↔
    Seed q 2 o H ∨ ∃ K R S,Seed q 2 o K ∧ Admissible q o K R S ∧
       ∃ z, ‖z‖=1 ∧ twist K R S z=H := Classification_gram a n

example (a : 2≤q) (n : Fintype.card I=2*q) (p : Odd q) :
    Solution q o H ↔ Seed q 2 o H := odd_classification a n p

example (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H)
    (b : residual q H < 1/(16000000*(q:ℝ)^2*(q-1))) :
    ∃ B,Solution q o B ∧ ‖H-B‖ ≤ 130*(2*Real.sqrt (((q:ℝ)-1)*residual q H))/q :=
  (regular_ready a n t b).recover

example (p : 0<q) (n : Fintype.card I=2*q) (t : Seed q 2 o K) :
    Module.finrank ℝ (directions q o K)+1=Nat.card (graph K).ConnectedComponent := formula t p n

example (a : 2≤q) (n : Fintype.card I=2*q) (h : (locus q o).Nonempty) :
    ((∀ K, Seed q 2 o K → count K=1 ∨
      count K=2 ∧ ∃ R S,Admissible q o K R S) → IsGreatest (rates q o) 1) ∧
    (¬AllPass q o → IsGreatest (rates q o) (1/2)) := sharp a n h

example (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H) (h : (locus q o).Nonempty) :
    (Metric.infDist H {B | Solution q o B})^2 ≤
       4000000000*(∑ i∈range (q-1),1/((i:ℝ)+1))*residual q H := harmonic_global a n t h

example (a : 2≤q) (b : Fintype.card I=q) (t : Torus o H) (h : (locus q o).Nonempty) :
    distance q o H ≤ 200*hq q*‖errors q H‖ := single_global a b t h

example : (seeds 2 (none:Four.Ix)).ncard=6 ∧ (circles 2 (none:Four.Ix)).ncard=9 ∧
    IsGreatest (rates 2 (none:Four.Ix)) (1/2) := ⟨Four.six,Four.nine,Four.sharp_four⟩
example : ¬ Seed 2 2 (none:Four.Ix) (fun _ _ => 1) := by
  intro h
  have k := h.exact.2 none (some 0) (by simp) 1 (by decide) (by decide)
  norm_num [sums,quot,Four.num] at k

#print axioms classification
#print axioms even_rectangle
#print axioms circle_count
#print axioms dimension
#print axioms original_global
#print axioms odd_recovery
#print axioms formula
#print axioms row_kernel
#print axioms off_seed
#print axioms sharp
#print axioms harmonic_global
#print axioms single_global
#print axioms algorithm
#print axioms Four.sharp_four
#print axioms Four.k33
end Check

namespace PhasePowers.Four
example : {H : M | Solution 2 base H ∧ ∀ i j, (H i j).im = 0}.ncard = 6 := by
  change realLocus.ncard = 6
  rw [real_eq,six]
example (C : Set M) (hc : C ∈ circles 2 base) :
    (connectedComponentIn (C \ realLocus) '' (C \ realLocus)).ncard = 2 := arc_count hc
example : (connectedComponentIn nonreal '' nonreal).ncard = 18 := all_arcs
#print axioms real_eq
#print axioms branch_embedding
#print axioms ends
#print axioms two_arcs
#print axioms all_arcs
end PhasePowers.Four

namespace PhasePowers
open Matrix
variable {I : Type} [Fintype I] {q : ℕ} {o : I} {H : Mat I}
example (t : Torus o H) {b : ℝ} (e : 0 ≤ b) :
    residual q H ≤ b ↔ ∀ k : ℕ, 0<k → k<q → ∀ i j, i≠j →
    ‖(powers H k * (powers H k)ᴴ) i j‖ ≤ b ∧
    ‖((powers H k)ᴴ * powers H k) i j‖ ≤ b := gram_residual t e
example (a : 2≤q) (n : Fintype.card I=2*q) (p : Odd q) (t : Torus o H)
    (b : residual q H < 1/(16000000*(q:ℝ)^2*(q-1))) :
    ∃ K, Seed q 2 o K ∧ ‖H-K‖ ≤ 130*(2*Real.sqrt (((q:ℝ)-1)*residual q H))/q ∧
      ∀ i j,∀ z : ℂ,z^q=1 → z≠K i j → ‖H i j-K i j‖<‖H i j-z‖ :=
  odd_recovery (regular_ready a n t b) p
#print axioms gram_residual
#print axioms odd_seed_bounds
#print axioms Ready.simple_nearest
#print axioms single_nearest
end PhasePowers

namespace PhasePowers
open Finset
open scoped Classical
example {I : Type} [Fintype I] {q : ℕ} {o : I} {H : Mat I}
    (a : 2≤q) (n : Fintype.card I=q) (t : Torus o H)
    (b : hq q*‖errors q H‖ < 1/100) (i j : I) (ne : i≠j) (z : ℂ) (h : z^q=1) :
    (univ.filter fun l => (q:ℝ)*‖H i l/H j l-z‖ < 1/4).card=1 := single_disk a n t b i j ne z h
#print axioms single_disk
end PhasePowers
