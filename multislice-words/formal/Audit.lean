import Article
open Multislice Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {μ : P → ℕ} {ν : B → ℕ} (len : Fintype.card I = ∑ p, μ p) (mass : Fintype.card I = ∑ b, ν b)
    (D : AddSubgroup (Word I B → G)) (lo : ACode I G μ ν ≤ D) (hi : D ≤ CCode I G μ ν)

example : ACode I G μ ν ≤ BCode I G μ ν := a_to_b
example : BCode I G μ ν ≤ CCode I G μ ν := b_to_c
include len mass lo hi in
example :
    (D ≠ ⊥ ↔ Nontrivial G ∧ ∀ T : Finset B, ∑ b∈T, ν b ≤ ∑ p, min T.card (μ p)) ∧
    (D ≠ ⊥ → IsLeast {n : ℕ | ∃ f∈D, f≠0 ∧ (supp f).card=n}
      (∏ p, (μ p).factorial)) := all_codes len mass D lo hi

include len hi in
example {a : P} (h : ∀ p, μ p ≤ μ a) (p : 0<μ a) (f : Word I B → G) (m : f∈D)
    (nz : f≠0) :
    (∃ i∈(univ:Finset I), μ a ≤ (letters (supp f) i).card) ∧
      (∏ p, (μ p).factorial) ≤ (supp f).card := H9 (valid_of len (hi m) nz) h p

include len lo hi in
example (f : Word I B → G) :
    (f∈D ∧ (supp f).card=∏ a, (μ a).factorial) ↔
      (∀ x, f x≠0 → content univ x=ν) ∧ Listed f univ μ (supp f) := H10 len D lo hi

include len mass lo hi in
example [Nontrivial G] :
    (∃ f∈D, (supp f).card=price μ ∧ ¬Elementary univ μ (supp f)) ↔
      fits μ ν 2 ∨ fits μ ν 1 := H11 len mass D lo hi

include len mass lo hi in
example (c : G) (n : c≠0) (t : c+c=0) :
    (∃ f∈D, (∃ x,f x=c) ∧ (supp f).card=price μ ∧
      ¬∃ g∈CCode I ℤ μ ν, supp g=supp f) ↔ 2≤twos μ ∧ fits μ ν 1 :=
  H11a len mass D lo hi c n t

include len in
example (x : Word I B) (A : Lists I B) (ax : ∀ i, A i (x i)) (c : G) (n : c≠0) :
    (∃ f∈ACode I G μ (content univ x), f x=c ∧ (supp f).card=price μ ∧ Allowed A (supp f)) ↔
      Packing A x univ μ := H11b len _ le_rfl a_to_c ax n

example (n d : ℕ) (R : Type) [CommRing R] :
    Submodule.map (Hook.evaluate R n) (MvPolynomial.restrictTotalDegree (Hook.Var n) R d)
      = Hook.checks R n d := Hook.H12 R

example (n d : ℕ) (K : Type) [Field K] :
    Module.finrank K (Hook.polynomials K n d) =
      Fintype.card {σ : Equiv.Perm (Fin n) // ∃ T : Finset (Fin n), n-d ≤ T.card ∧
        ∀ i∈T, ∀ j∈T, i < j → σ i < σ j} := by
  rw [Hook.field_dimension]
  exact Fintype.card_congr (Equiv.refl _)

#print axioms Multislice.a_to_b
#print axioms Multislice.b_to_c
#print axioms Multislice.H9
#print axioms Multislice.all_codes
#print axioms Multislice.unique_anchor
#print axioms Multislice.not_last
#print axioms Multislice.H10_forward
#print axioms Multislice.H10_backward
#print axioms Multislice.H10
#print axioms Multislice.H11
#print axioms Multislice.H11a
#print axioms Multislice.H11b
#print axioms Multislice.integer_iff
#print axioms Multislice.Hook.H12
#print axioms Multislice.Hook.split
#print axioms Multislice.Hook.field_dimension
end

open Multislice Finset
open scoped Classical
example {I B P : Type} [Fintype I] [Fintype B] (μ : P → ℕ) (ν : B → ℕ) :
    ∃ Q : Submodule ℤ (Word I B → ℤ), IsCompl (saturatedSpan (ACode I ℤ μ ν)) Q :=
  pure_direct_summand μ ν
example {P : Type} [Fintype P] (μ : P → ℕ) :
    (∏ i, (μ i).factorial) = ∏ j ∈ range (∑ i, μ i), (j+1) ^ (univ.filter (fun i => j < μ i)).card :=
  conjugate_price μ
example (n d : ℕ) (R : Type) [Ring R] :
    Hook.rows R n d = Hook.checks R n d := Hook.equality R
#print axioms saturated_summand
#print axioms extension_eq
#print axioms content_saturation
#print axioms Hook.equality
#print axioms conjugate_price

example (n d : ℕ) (R : Type) [Ring R] :
    Hook.ordered R n d = Hook.checks R n d := Hook.H12_ordered R
#print axioms Hook.H12_ordered

namespace Multislice.Binary
open Module
example {I B G V : Type} [AddCommGroup G] [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {R : Finset I}
    {f : Word I B → G} (L : I → Dual (ZMod 2) V) (w : V → Word I B)
    {S : Finset (Word I B)} (hs : ∀ y, y∈S ↔ ∃ u, w u=y)
    (span : Submodule.span (ZMod 2) (L '' (R : Set I)) = ⊤)
    (out : ∀ i, i∉R → L i=0)
    (reads : ∀ i z u, w z i=w u i ↔ L i z=L i u)
    (fixed : ∀ z, content R (w z) = content R (w 0))
    (nz : f (w 0) ≠ 0) (torsion : f (w 0)+f (w 0)=0) (constant : ∀ z, f (w z) = f (w 0)) :
    Nonempty (Pattern R S f (finrank (ZMod 2) V)) :=
  pattern_of_spanning L w hs span out reads fixed nz torsion constant
#print axioms spanning_coordinates
#print axioms mask_value
#print axioms pattern_of_spanning
end Multislice.Binary

#print axioms Multislice.Binary.mask_roundtrip
#print axioms Multislice.Binary.pattern_dual
