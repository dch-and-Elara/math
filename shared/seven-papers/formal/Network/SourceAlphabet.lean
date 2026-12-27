import Network.SlidingLower

namespace Network
open Finset

variable {s n : ℕ} (G : Topology s n)

/-- A separate nonempty finite alphabet at each source and each wire.
    The terminal alphabet is identified with its requested source alphabet. -/
structure FiniteCode where
  X : Fin s → Type
  W : Fin n → Type
  [fx : ∀ i, Fintype (X i)]
  [fw : ∀ v, Fintype (W v)]
  [nx : ∀ i, Nonempty (X i)]
  [nw : ∀ v, Nonempty (W v)]
  terminal : ∀ v : DemandGate G, X (demandGroup G v) ≃ W v
  gates : Diagram G X W

attribute [instance] FiniteCode.fx FiniteCode.fw FiniteCode.nx FiniteCode.nw

namespace FiniteCode

variable {G} (F : FiniteCode G)

abbrev Words := ∀ i, F.X i
def success (x : F.Words) := ∀ v : DemandGate G,
    run G F.gates x v = F.terminal v (x (demandGroup G v))

open Classical in
noncomputable def bad : Finset F.Words := univ.filter fun x => ¬F.success x
noncomputable def error := (F.bad.card : ℝ) / Fintype.card F.Words
noncomputable def rate (N : ℝ) : Rate G :=
  (fun i => Real.logb 2 (Fintype.card (F.X i)) / N,
    fun v => Real.logb 2 (Fintype.card (F.W v)) / N)

noncomputable def down (A : Type) [Fintype A] := ⌊Real.logb 2 (Fintype.card A)⌋₊
noncomputable def up (A : Type) [Fintype A] := ⌈Real.logb 2 (Fintype.card A)⌉₊

theorem down_bounds (A : Type) [Fintype A] [Nonempty A] :
    2^down A ≤ Fintype.card A ∧ Fintype.card A ≤ 2 * 2^down A := by
  have h : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 ≤ Real.logb 2 (Fintype.card A) := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast (Fintype.card_pos (α := A)))
  have h₁ := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) h).mp (Nat.floor_le hl)
  have h₂ := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) h).mp
    (Nat.lt_floor_add_one (Real.logb 2 (Fintype.card A)))
  rw [Real.rpow_natCast] at h₁
  rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one,mul_comm] at h₂
  change (2:ℝ)^down A ≤ (Fintype.card A:ℝ) at h₁
  change (Fintype.card A:ℝ) < 2 * (2:ℝ)^down A at h₂
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂.le⟩

theorem up_bound (A : Type) [Fintype A] [Nonempty A] : Fintype.card A ≤ 2^up A := by
  have h : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have he := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) h).mp
    (Nat.le_ceil (Real.logb 2 (Fintype.card A)))
  rw [Real.rpow_natCast] at he
  change (Fintype.card A:ℝ) ≤ 2^up A at he
  exact_mod_cast he

noncomputable def d (i : Fin s) := down (F.X i)
noncomputable def b (v : Fin n) := up (F.W v)

set_option maxHeartbeats 1000000 in
theorem binary_restriction :
    ∃ g : Discrete G F.d F.b 2 2, binaryBlockError G g ≤ (2:ℝ)^s * F.error := by
  classical
  let V := DiscreteValue G F.d F.b 2 2
  let E (i : Fin s) : Digits 2 (F.d i) ↪ F.X i :=
    (Function.Embedding.nonempty_of_card_le
      (by rw [digits_card]; exact (down_bounds _).1)).some
  let W (v : Fin n) (h : G.demand v = none) : F.W v ↪ V v :=
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_congr (wireLabels G (d := F.d) (b := F.b) (p := 2) (q := 2) h),
        digits_card]
      exact up_bound _)).some
  let endpoint (v : DemandGate G) (y : F.W v) : V v :=
    (demandLabels G (demandGroup_spec G v)).symm
      (Function.invFun (E _) ((F.terminal v).symm y))
  let enc (v : Fin n) (y : F.W v) : V v :=
    if h : G.demand v = none then W v h y else endpoint ⟨v,Option.isSome_iff_ne_none.mpr h⟩ y
  let dec (v : Fin n) (h : G.demand v = none) := Function.invFun (W v h)
  have he (v : Fin n) (h : G.demand v = none) (y : F.W v) : dec v h (enc v y) = y := by
    rw [show enc v y = W v h y from dite_eq_left h]
    exact Function.leftInverse_invFun (W v h).injective y
  let g : Discrete G F.d F.b 2 2 := fun v p => enc v (F.gates v
    (fun i => E i (p.1 i), fun w => dec w (G.incomingWire v w w.property) (p.2 w)))
  let raw (x : BinarySources F.d) : F.Words := fun i => E i (x i)
  have good (x : BinarySources F.d) (hx : F.success (raw x)) : BinarySuccess G g x := by
    have hrun (v : Fin n) : run G g x v = enc v (run G F.gates (raw x) v) := by
      apply run_unique
      intro w
      rw [run_ports G F.gates (raw x) w]
      change enc w (F.gates w (ports G w (raw x) (run G F.gates (raw x)))) =
        enc w (F.gates w (fun j => raw x j,fun j : G.incoming w =>
          dec j (G.incomingWire w j j.property) (enc j (run G F.gates (raw x) j))))
      simp only [he]
      rfl
    intro v
    rw [hrun,hx v,show enc v (F.terminal v (raw x (demandGroup G v))) =
        endpoint v _ from dite_eq_right (by simp [demandGroup_spec G v])]
    apply (demandLabels G (demandGroup_spec G v)).injective
    simp only [endpoint,Equiv.apply_symm_apply,Equiv.symm_apply_apply,demandLabels_wanted,raw]
    exact Function.leftInverse_invFun (E _).injective _
  let bad' := univ.filter (fun x => ¬BinarySuccess G g x)
  have hbad : bad'.card ≤ F.bad.card := by
    refine card_le_card_of_injOn raw (fun x hx => mem_filter.mpr
      ⟨mem_univ _,fun h => (mem_filter.mp hx).2 (good x h)⟩) ?_
    exact fun x _ y _ h => funext fun i => (E i).injective (congrFun h i)
  have hsize : Fintype.card F.Words ≤ 2^s * Fintype.card (BinarySources F.d) := by
    unfold Words BinarySources
    rw [Fintype.card_pi,Fintype.card_pi]
    have hh := prod_le_prod (s := univ) (fun (i : Fin s) _ => (down_bounds (F.X i)).2)
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
    refine hh.trans_eq (congrArg (fun z => 2^s * z) (prod_congr rfl ?_))
    intro i _
    exact (digits_card 2 (F.d i)).symm
  refine ⟨g,?_⟩
  change (bad'.card : ℝ) / Fintype.card (BinarySources F.d) ≤
    2^s * ((F.bad.card : ℝ) / Fintype.card F.Words)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (Fintype.card F.Words : ℝ) ≤ 2^s * Fintype.card (BinarySources F.d) := by
    exact_mod_cast hsize
  exact (mul_le_mul (Nat.cast_le.mpr hbad) hc (by positivity) (by positivity)).trans_eq
    (by ring)

#print axioms Network.FiniteCode.binary_restriction

end FiniteCode
end Network
