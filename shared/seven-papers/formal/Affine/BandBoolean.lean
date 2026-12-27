import Affine.BandBasis
open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def parity_test (F : Cube κ →ₗ[Bit] Cube ι) (x : Cube ι) :=
  1 - 2 * 𝔼 a, ch (F a) x

lemma parity_boolean (F : Cube κ →ₗ[Bit] Cube ι) : Boolean (parity_test F) := by
  intro x
  by_cases h : ∀ a, ch (F a) x = 1
  · norm_num [parity_test,h]
  push Not at h
  obtain ⟨a,ha⟩ := h
  have he := Fintype.expect_equiv (Equiv.addRight a) (fun b => ch (F (b+a)) x)
    (fun b => ch (F b) x) (fun _ => rfl)
  simp only [map_add, ch_add, ← expect_mul] at he
  have hz := (mul_eq_zero.mp (show (𝔼 b, ch (F b) x) * (ch (F a) x - 1) = 0 by
    rw [mul_sub, he, mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ha)
  simp [parity_test,hz]

lemma ft_test (F : Cube κ →ₗ[Bit] Cube ι) (v : Cube ι) :
    ft (parity_test F) v = (if v=0 then 1 else 0) -
      2 * 𝔼 a, if F a = v then (1:ℝ) else 0 := by
  simp only [ft, parity_test, sub_mul, one_mul, mul_assoc, expect_sub_distrib,
    ch_mean, ← mul_expect, expect_mul]
  rw [expect_comm]
  simp [← ch_add, ch_mean, add_zero_iff]

lemma ft_test_active {F : Cube κ →ₗ[Bit] Cube ι} (hF : Function.Injective F) (a : Cube κ)
    (ha : F a = 0 → Fintype.card κ = 0) : ft (parity_test F) (F a) ≠ 0 := by
  simp only [ft_test, Fintype.expect_eq_sum_div_card,hF.eq_iff,sum_ite_eq',mem_univ,
    ite_true,Cube,Fintype.card_fun,ZMod.card]
  split
  · rename_i h; norm_num [ha h]
  · simp

def Obstruction (f : Cube ι → ℝ) (d : ℕ) :=
  ∀ A : Matrix ι ι Bit, A.det ≠ 0 → ∀ b, ∃ v, ft (f ∘ affine A b) v ≠ 0 ∧ d ≤ wt v

theorem boolean_sharp {p : Cube κ →ₗ[Bit] Cube ι} {k : ℕ} (hp : Separated p k)
    (hk : k ≤ Fintype.card ι) :
    ∃ f : Cube ι → ℝ, Boolean f ∧ InBands p k f ∧ Obstruction f (k+Fintype.card κ) := by
  obtain ⟨J,_,hc⟩ := exists_subset_card_eq (s:= (univ : Finset ι)) (n:=k) (by simpa)
  let F := joined p J
  have hin : Function.Injective F := joined_inj (by rwa [hc])
  refine ⟨parity_test F,parity_boolean F,?_,lower_of_freq ?_⟩
  · intro u hu
    have hex : ∃ a, F a = u := by
      by_contra! hn
      have h : u ≠ 0 := fun he => hn 0 ((map_zero _).trans he.symm)
      exact hu (by simp [ft_test,hn,h])
    obtain ⟨a,rfl⟩ := hex
    let c : Cube κ := fun j => a (.inl j)
    let b : Cube J := fun i => a (.inr i)
    refine ⟨c,?_⟩
    change wt (p c + raw J b + p c) ≤ k
    rw [add_comm (p c),cancel_pair,← hc]
    exact card_le_card (raw_sub _ _)
  intro T
  obtain ⟨a,h⟩ := heavy_translate (T.toLinearMap.comp F) (T.injective.comp hin)
    0 univ (fun _ => subset_univ _)
  simp only [zero_add, inter_univ, LinearMap.comp_apply,LinearEquiv.coe_toLinearMap] at h
  refine ⟨F a, ft_test_active hin _ (fun he => ?_), ?_⟩
  · simpa [he,wt,sites] using h
  · simpa [Fintype.card_sum,hc,add_comm,wt] using h

def blocks (B : ι → κ) : Cube κ →ₗ[Bit] Cube ι where
  toFun a := a ∘ B
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ends (k : ℕ) (f : Cube ι → ℝ) :=
  ∀ u, ft f u ≠ 0 → wt u ≤ k ∨ Fintype.card ι ≤ wt u + k

def ones (ι : Type*) [Fintype ι] [DecidableEq ι] := blocks (fun _ : ι => ())

lemma ends_iff (k : ℕ) (f : Cube ι → ℝ) : ends k f ↔ InBands (ones ι) k f := by
  have he (u : Cube ι) (a : Cube Unit) (ha : a () = 1) :
      wt (u+ones ι a) + wt u = Fintype.card ι := by
    have hs : sites (u+ones ι a) = (sites u)ᶜ := by
      ext i
      rcases bit_cases (u i) with h|h <;> simp [ones,blocks,ha,h]
    rw [wt,wt,hs,card_compl_add_card]
  constructor
  · intro h u hu
    rcases h u hu with hl|hl
    · exact ⟨0, by simpa⟩
    exact ⟨fun _ => 1,by have := he u (fun _ => 1) rfl; omega⟩
  · intro h u hu
    obtain ⟨a,ha⟩ := h u hu
    rcases bit_cases (a ()) with h'|h'
    · have hh : a = 0 := funext fun j => by cases j; exact h'
      exact Or.inl (by simpa [hh] using ha)
    exact Or.inr (by have := he u a h'; omega)

lemma ones_sep {d : ℕ} (hd : d < Fintype.card ι) : Separated (ones ι) d := by
  intro a ha
  have hn : a () ≠ 0 := fun h => ha (funext fun j => by cases j; exact h)
  simpa [wt,sites,ones,blocks,hn] using hd

lemma budget_one (k : ℕ) : budget 1 k = k*2^k := by
  cases k with
  | zero => simp [budget]
  | succ k => simp [budget,pow_succ]; ring

theorem ends_boolean_upper {k : ℕ} {f : Cube ι → ℝ}
    (hn : max (4*k) (k*2^k) < Fintype.card ι) (hb : ends k f) (hf : Boolean f) :
    ∃ (A : Matrix ι ι Bit) (K : Finset ι), A.det ≠ 0 ∧
      DegreeLE (f ∘ affine A 0) (k+1) ∧ Uses (f ∘ affine A 0) K ∧ K.card ≤ k*2^k+1 := by
  simpa [budget_one] using boolean_upper (ones_sep (by simpa [budget_one] using hn))
    ((ends_iff _ _).mp hb) hf

theorem ends_boolean_sharp {k : ℕ} (hn : k < Fintype.card ι) :
    ∃ f : Cube ι → ℝ, Boolean f ∧ ends k f ∧ Obstruction f (k+1) := by
  simpa [ends_iff] using boolean_sharp (ones_sep hn) hn.le

#print axioms boolean_sharp
#print axioms ends_boolean_upper
#print axioms ends_boolean_sharp

end
end Affine.Band
