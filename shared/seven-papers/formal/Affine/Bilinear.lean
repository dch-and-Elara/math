import Affine.FiniteRearrange

open scoped BigOperators
open Finset

namespace Affine

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {R ι ω : Type*} [AddCommGroup R] [Fintype R] [Fintype ι] [DecidableEq ι] [Fintype ω]

private def shiftEquiv (d : R) : Equiv.Perm R :=
  { toFun := (· + d)
    invFun := (· - d)
    left_inv := fun _ => add_sub_cancel_right _ _
    right_inv := fun _ => sub_add_cancel _ _ }

private theorem restrained_correlation_step
    (ord : ι → LinearOrder R) (F H : (ι → R) → ℝ)
    (hF : OrderedCoordinates ord F) (hH : OrderedCoordinates ord H)
    (d : ι → R) (S : Finset ι) (i : ι) (hi : i ∉ S) :
    (𝔼 x, F x * H (x + truncateShift (insert i S) (fun _ : Unit => d) ())) ≤
      𝔼 x, F x * H (x + truncateShift S (fun _ : Unit => d) ()) := by
  classical
  letI : LinearOrder R := ord i
  let E := Equiv.funSplitAt i R
  let p := shiftEquiv (d i)
  let s := truncateShift S (fun _ : Unit => d) ()
  let C (z : { j : ι // j ≠ i } → R) (a : R) := F (E.symm (a, z))
  let K (z : { j : ι // j ≠ i } → R) (a : R) := H (E.symm (a, z) + s)
  have hsplit (a b : R) (z : { j : ι // j ≠ i } → R) (v : ι → R) (hv : v i = 0) :
      E.symm (b, z) + v = Function.update (E.symm (a, z) + v) i b := by
    funext j
    by_cases h : j = i
    · subst j; simp [E, hv]
    · simp [E, h]
  have hC (z : { j : ι // j ≠ i } → R) : Monotone (C z) := by
    intro a b h
    simpa only [C, add_zero] using show F (E.symm (a,z) + 0) ≤ F (E.symm (b,z) + 0) from by
      rw [hsplit a a z 0 rfl, hsplit a b z 0 rfl]
      exact hF i _ h
  have hK (z : { j : ι // j ≠ i } → R) : Monotone (K z) := by
    intro a b h
    have hs : s i = 0 := by simp [s, truncateShift, hi]
    change H (E.symm (a,z) + s) ≤ H (E.symm (b,z) + s)
    rw [hsplit a a z s hs, hsplit a b z s hs]
    exact hH i _ h
  have hshift (x : ι → R) :
      x + truncateShift (insert i S) (fun _ : Unit => d) () =
        E.symm (p (E x).1, (E x).2) + s := by
    funext j
    by_cases h : j = i
    · subst j; simp [E, p, shiftEquiv, s, truncateShift, hi]
    · simp [E, s, truncateShift, h]
  rw [Fintype.expect_equiv E _ (fun az => C az.2 az.1 * K az.2 (p az.1)) (fun x => by
    change F x * H (x + truncateShift (insert i S) (fun _ : Unit => d) ()) =
      F (E.symm (E x)) * H (E.symm (p (E x).1, (E x).2) + s)
    rw [E.symm_apply_apply, hshift])]
  rw [Fintype.expect_equiv E _ (fun az => C az.2 az.1 * K az.2 az.1) (fun x => by
    change F x * H (x + s) = F (E.symm (E x)) * H (E.symm (E x) + s)
    rw [E.symm_apply_apply])]
  rw [← univ_product_univ, expect_product, expect_product,
    expect_comm (univ : Finset R), expect_comm (univ : Finset R)]
  exact expect_le_expect (fun z _ => mean_rearrange_mul (C z) (K z) (hC z) (hK z) p)

theorem product_correlation_rearrange (ord : ι → LinearOrder R) (F H : (ι → R) → ℝ)
    (hF : OrderedCoordinates ord F) (hH : OrderedCoordinates ord H) (d : ι → R) :
    (𝔼 x, F x * H (x + d)) ≤ 𝔼 x, F x * H x := by
  have hs (S : Finset ι) :
      (𝔼 x, F x * H (x + truncateShift S (fun _ : Unit => d) ())) ≤ 𝔼 x, F x * H x := by
    induction S using Finset.induction_on with
    | empty =>
      have h : truncateShift ∅ (fun _ : Unit => d) () = 0 := by funext i; simp [truncateShift]
      simp [h]
    | @insert i S hi ih => exact (restrained_correlation_step ord F H hF hH d S i hi).trans ih
  have h : truncateShift univ (fun _ : Unit => d) () = d := by funext i; simp [truncateShift]
  simpa only [h] using hs univ

theorem finite_profile_bilinear (ord : ι → LinearOrder R) (F H : (ι → R) → ω → ℝ)
    (hF : ∀ w, OrderedCoordinates ord (fun x => F x w))
    (hH : ∀ w, OrderedCoordinates ord (fun x => H x w)) (d : ω → ι → R) :
    (𝔼 x, shiftedProfile F d x * shiftedProfile H d x) ≤
      𝔼 x, shiftedProfile F 0 x * shiftedProfile H 0 x := by
  have hf (w w' : ω) :
      (𝔼 x, F (x + d w) w * H (x + d w') w') ≤ 𝔼 x, F x w * H x w' := by
    rw [Fintype.expect_equiv (shiftEquiv (d w)) _
      (fun x => F x w * H (x + (d w' - d w)) w') (fun x => by
        change F (x + d w) w * H (x + d w') w' =
          F (x + d w) w * H ((x + d w) + (d w' - d w)) w'
        congr 2
        abel)]
    exact product_correlation_rearrange ord _ _ (hF w) (hH w') _
  simp_rw [shiftedProfile, Pi.zero_apply, add_zero, expect_mul_expect,
    expect_comm (univ : Finset (ι → R)) (univ : Finset ω)]
  exact expect_le_expect (fun w _ => expect_le_expect (fun w' _ => hf w w'))

#print axioms finite_profile_bilinear

end Affine
