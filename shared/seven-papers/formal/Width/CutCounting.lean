import Width.ActiveBlock
import ThetaGauge.Gauge

open scoped Matrix BigOperators

namespace Width

variable {A S : Type*} [Fintype A] [Fintype S]
    {E : Edges A S} {n : ℕ} {s t : S}

theorem active_start_value (u : CutState E n s t 0) : u.val = s := by
  obtain ⟨p,hp,hw⟩ := u.property.1
  rw [List.length_eq_zero_iff] at hp
  subst p
  exact hw.symm

theorem active_finish_value (u : CutState E n s t n) : u.val = t := by
  obtain ⟨p,hp,hw⟩ := u.property.2
  have he : p.length = 0 := by omega
  rw [List.length_eq_zero_iff] at he
  subst p
  exact hw

instance : Subsingleton (CutState E n s t 0) :=
  ⟨fun u v => Subtype.ext ((active_start_value u).trans (active_start_value v).symm)⟩

theorem finish_subsingleton : Subsingleton (CutState E n s t n) :=
  ⟨fun u v => Subtype.ext ((active_finish_value u).trans (active_finish_value v).symm)⟩

theorem reach_nonempty_segment {i : ℕ} {u : S} (h : Reachable E s i u) :
    Nonempty (Segment E 0 i s u) := by
  obtain ⟨p,hp,hP⟩ := h
  subst i
  exact ⟨⟨p.get, by simpa only [List.ofFn_get] using hP⟩⟩

noncomputable def prefixCounts (i : ℕ) (u : CutState E n s t i) : ℝ :=
  block E 0 i u.val s

theorem prefixCounts_pos {i : ℕ} (u : CutState E n s t i) :
    0 < prefixCounts i u := by
  change 0 < (Fintype.card (Segment E 0 i s u.val) : ℝ)
  exact_mod_cast (Fintype.card_pos_iff.mpr (reach_nonempty_segment u.property.1))

theorem prefixCounts_step (u₀ : CutState E n s t 0) {i j : ℕ} (hij : i ≤ j) :
    (activeBlock E n s t i j).map blockRingHom *ᵥ prefixCounts i = prefixCounts j := by
  classical
  have he := congrArg (fun M : Matrix (CutState E n s t j) (CutState E n s t 0) ℕ =>
    M.map blockRingHom) (activeBlock_mul (Nat.zero_le i) hij)
  rw [Matrix.map_mul] at he
  funext v
  have h := congrFun (congrFun he v) u₀
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply, blockRingHom,
    prefixCounts, activeBlock, active_start_value u₀, Nat.sub_zero] using h.symm

theorem prefixCounts_start (u₀ : CutState E n s t 0) : prefixCounts 0 u₀ = 1 := by
  classical
  simp [prefixCounts, active_start_value u₀, block_zero]

theorem prefixCounts_finish {r : A → A → Prop} (C : Code r E n s t)
    (u : CutState E n s t n) :
    prefixCounts n u = Fintype.card (AcceptedWord E n s t) := by
  rw [prefixCounts, active_finish_value u, accepted_card_eq_block C]

theorem start_active_of_nonempty [Nonempty (AcceptedWord E n s t)] :
    Nonempty (CutState E n s t 0) := by
  obtain ⟨a,⟨p,_⟩⟩ := ‹Nonempty (AcceptedWord E n s t)›
  exact ⟨⟨s,⟨[],rfl,rfl⟩,⟨List.ofFn p.val,by simp,p.property⟩⟩⟩

theorem finish_active_of_nonempty [Nonempty (AcceptedWord E n s t)] :
    Nonempty (CutState E n s t n) := by
  obtain ⟨a,⟨p,_⟩⟩ := ‹Nonempty (AcceptedWord E n s t)›
  exact ⟨⟨t,⟨List.ofFn p.val,by simp,p.property⟩,⟨[],by simp,rfl⟩⟩⟩

theorem theta_of_singleton {V : Type*} [Fintype V] [Subsingleton V]
    (Q : V → V → Prop) (hq : ∀ u v, Q u v → u ≠ v)
    (w : V → ℝ) (u : V) (hw : 0 ≤ w u) :
    ThetaGauge.W Q w = w u := by
  classical
  let : Unique V := { default := u, uniq := fun j => Subsingleton.elim _ _ }
  refine le_antisymm ?_ ?_
  · simpa [show (default : V) = u from Subsingleton.elim _ _, abs_of_nonneg hw] using ThetaGauge.W_le_sum_abs Q hq w
  · simpa [abs_of_nonneg hw] using ThetaGauge.abs_apply_le_W Q hq w u

end Width

