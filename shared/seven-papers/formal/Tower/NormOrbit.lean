import Tower.NormCycle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Seven.Tower.Norm
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]

def branch (F : Type) [Field F] : F[X] := X^4 - 76*X^3 - 306*X^2 - 316*X - 71
def changeRoot (z : F) := 16*z^3-36*z^2-40*z+73

theorem change_mem (z : F) (hz : model z = 0) : changeRoot z ∈ (branch F).rootSet F := by
  have hd : (branch F).natDegree = 4 := by unfold branch; compute_degree!
  have hn : branch F ≠ 0 := fun h => by rw [h,natDegree_zero] at hd; contradiction
  rw [mem_rootSet_of_ne hn]
  simp only [branch,map_sub,map_pow,map_mul,map_ofNat,aeval_X,changeRoot]
  unfold model at hz
  linear_combination (65536*z^8-458752*z^7+614400*z^6+1912832*z^5-4349696*z^4-
    1752576*z^3+7153920*z^2-559104*z-2820864)*hz

theorem change_separates (h : Signs p) (z : F) (hz : model z = 0) :
    changeRoot (1-z) ≠ changeRoot z := by
  let s := z^2-z-2
  have hs : s^2 = 3 := by unfold s; unfold model at hz; linear_combination hz
  have hd : (16:F) ≠ 0 := by
    have hp : 33 < p := h.2.1
    have e : ((16:ℕ):F) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using e
  have hu : 16*s-28 ≠ 0 := by
    intro e
    apply hd
    linear_combination 256*hs - (16*s+28)*e
  intro e
  apply (quartic_square h z hz).2
  apply mul_left_cancel₀ hu
  unfold s changeRoot at *
  linear_combination e

private theorem four_inj {W : Type} (x : Fin 4 → W) (φ : W → W)
    (step : ∀ i, φ (x i) = x (i+1)) (hne : x 2 ≠ x 0) : Function.Injective x := by
  have next {i j} (e : x i = x j) : x (i+1) = x (j+1) :=
    (step i).symm.trans ((congrArg φ e).trans (step j))
  have e01 : x 0 ≠ x 1 := fun e => hne (e.trans (next e)).symm
  have e12 : x 1 ≠ x 2 := fun e => e01 (next (next (next e)))
  have e23 : x 2 ≠ x 3 := fun e => e01 (next (next e))
  have e30 : x 3 ≠ x 0 := fun e => e01 (next e)
  have e13 : x 1 ≠ x 3 := fun e => hne (next e)
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (e01 e).elim
    | exact (e12 e).elim
    | exact (e23 e).elim
    | exact (e30 e).elim
    | exact (e13 e).elim
    | exact (hne e).elim
    | exact (e01 e.symm).elim
    | exact (e12 e.symm).elim
    | exact (e23 e.symm).elim
    | exact (e30 e.symm).elim
    | exact (e13 e.symm).elim
    | exact (hne e.symm).elim

/-- The four actual branch roots, in Frobenius order. -/
theorem root_coordinates (h : Signs p) (z : F) (hz : model z = 0) :
    ∃ e : Fin 4 ≃ ↥((branch F).rootSet F),
      ∀ i, (e i).val = changeRoot (cycle p z i) := by
  let φ := frobenius F p
  have step (i : Fin 4) : φ (changeRoot (cycle p z i)) = changeRoot (cycle p z (i+1)) := by
    simp only [changeRoot,φ,map_add,map_sub,map_mul,map_ofNat,map_pow,quartic_cycle h _ hz]
  have next (i : Fin 4) (e : model (cycle p z i) = 0) : model (cycle p z (i+1)) = 0 := by
    rw [← quartic_cycle h _ hz]
    simpa only [model,map_add,map_sub,map_mul,map_ofNat,map_pow,map_one,map_zero] using
      congrArg (frobenius F p) e
  have er (i : Fin 4) : model (cycle p z i) = 0 := by
    have e0 : model (cycle p z 0) = 0 := hz
    fin_cases i
    · exact e0
    · exact next 0 e0
    · exact next 1 (next 0 e0)
    exact next 2 (next 1 (next 0 e0))
  let t (i : Fin 4) : ↥((branch F).rootSet F) := ⟨_,change_mem _ (er i)⟩
  have hi : Function.Injective t := fun _ _ e =>
    four_inj (fun i => changeRoot (cycle p z i)) φ step (change_separates h z hz)
      (congrArg Subtype.val e)
  have hd : (branch F).natDegree = 4 := by unfold branch; compute_degree!
  have : Finite ↥((branch F).rootSet F) := (branch F).rootSet_finite F
  have hc := (branch F).ncard_rootSet_le F
  rw [hd,Set.ncard_def,← Nat.card_fin 4] at hc
  exact ⟨Equiv.ofBijective t (hi.bijective_of_nat_card_le hc),fun _ => rfl⟩

/-- A geometric model on the four roots of the actual branch polynomial,
without any numbering or prescribed orbit type. -/
structure Fibre (C : Type) [AddCommGroup C] (p f : ℕ) [Fact p.Prime] where
  F : Type
  field : Field F
  charF : CharP F p
  alg : IsAlgClosed F
  J : Type
  group : AddCommGroup J
  φ : J →+ J
  ι : C →+ J
  inj : Function.Injective ι
  descent : ∀ x, x ∈ ι.range ↔ φ^[f] x = x
  coords : (twice J).ker ≃ (↥((branch F).rootSet F) → Bool)
  action : ∀ x y : (twice J).ker, φ x = y →
    ∀ i j : ↥((branch F).rootSet F), frobenius F p i.val = j.val → coords y j = coords x i

attribute [instance] Fibre.field Fibre.group Fibre.charF Fibre.alg

theorem Fibre.reduction {C : Type} [AddCommGroup C] {f : ℕ} (R : Fibre C p f)
    (h : Signs p) : Nonempty (Reduction C p f) := by
  let g : R.F[X] := X^4-2*X^3-3*X^2+4*X+1
  have hd : g.natDegree = 4 := by unfold g; compute_degree!
  have hm : g.Monic := by unfold g; monicity!
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero R.F g
    (by rw [degree_eq_natDegree hm.ne_zero,hd]; decide)
  have hr : model z = 0 := by simpa [g,model,map_ofNat] using hz
  obtain ⟨e,he⟩ := root_coordinates h z hr
  let c : (twice R.J).ker ≃ (Fin 4 → Bool) := R.coords.trans
    { toFun := fun t i => t (e i)
      invFun := fun u j => u (e.symm j)
      left_inv := by intro t; funext j; simp
      right_inv := by intro t; funext i; simp }
  refine ⟨⟨R.F,R.field,R.charF,z,hr,R.J,R.group,R.φ,R.ι,R.inj,R.descent,c,?_⟩⟩
  intro x y ht i j hij
  apply R.action x y ht (e i) (e j)
  rw [he,he]
  simp only [changeRoot,map_add,map_sub,map_mul,map_pow,map_ofNat,hij]

end
#print axioms root_coordinates
#print axioms Fibre.reduction
end Seven.Tower.Norm
