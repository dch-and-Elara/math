import SS3.Defect
import SS3.CoreMeet
import SS3.LatticeArithmetic
import SS3.MinimalOrder

/-! The rank restoration and the loss of the core have the same weighted
meet inequality. The sum therefore admits a least subgroup with defect one
in units of the subgroup order. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G]
variable {M : Matroid E} {W : E → Set G} {P J L : AddSubgroup G}
local notation "D" => defect (sums M W) (profile M W)

theorem Bad.defect_meet (hb : Bad M W) (P J : AddSubgroup G) :
    Nat.card (P ⊓ J : AddSubgroup G) * D (P ⊔ J) + Nat.card P * D (P ⊓ J) ≤
    Nat.card (P ⊓ J : AddSubgroup G) * D P + Nat.card P * D J := by
  have h := meet_total P J (profile M W)
  rw [← hb.defect_add _, ← hb.defect_add _, ← hb.defect_add _, ← hb.defect_add _] at h
  simp only [Nat.mul_add] at h
  have hc := core_meet_total P J (sums M W)
  omega

/-- Defect one in subgroup units. -/
def Low (M : Matroid E) (W : E → Set G) (P : AddSubgroup G) : Prop :=
  defect (sums M W) (profile M W) P ≤ Nat.card P

/-- Defect at most two in subgroup units. -/
def Narrow (M : Matroid E) (W : E → Set G) (P : AddSubgroup G) : Prop :=
  defect (sums M W) (profile M W) P ≤ 2 * Nat.card P

def LeastLow (M : Matroid E) (W : E → Set G) (L : AddSubgroup G) : Prop :=
  Low M W L ∧ ∀ Y, Low M W Y → L ≤ Y

def MinimalNarrow (M : Matroid E) (W : E → Set G) (P : AddSubgroup G) : Prop :=
  Narrow M W P ∧ ∀ I : AddSubgroup G, I ≤ P → Narrow M W I → P ≤ I

private theorem join_product (P J : AddSubgroup G) :
    Nat.card (P ⊓ J : AddSubgroup G) * Nat.card (P ⊔ J : AddSubgroup G) =
      Nat.card P * Nat.card J := (Nat.mul_comm _ _).trans (card_sup_mul_inf P J)

theorem Bad.low_inf (hb : Bad M W) (hp : Low M W P) (hj : Low M W J) :
    Low M W (P ⊓ J) :=
  lattice_low_low _ _ _ _ _ _ _ _ Nat.card_pos (join_product P J)
    (hb.defect_meet P J) hp hj (hb.defect_lower _)

theorem Bad.narrow_inf_low (hb : Bad M W) (hp : Narrow M W P) (hj : Low M W J) :
    Narrow M W (P ⊓ J) :=
  lattice_low_high _ _ _ _ _ _ _ _ Nat.card_pos (join_product P J)
    (hb.defect_meet P J) hp hj (hb.defect_lower _)

theorem Bad.narrow_inf_of_not_low (hb : Bad M W) (hp : Narrow M W P) (hj : Narrow M W J)
    (hn : ¬ Low M W (P ⊔ J)) : Narrow M W (P ⊓ J) :=
  lattice_high_high _ _ _ _ _ _ _ _ Nat.card_pos (join_product P J)
    (hb.defect_meet P J) hp hj (hb.defect_double hn)

theorem Narrow.minimal (hp : Narrow M W P) : ∃ Q, Q ≤ P ∧ MinimalNarrow M W Q := by
  obtain ⟨Q,hle,hQ,hmin⟩ := exists_minimal_subgroup (Narrow M W) P hp
  exact ⟨Q,hle,hQ,hmin⟩

theorem MinimalNarrow.ne_bot (hp : MinimalNarrow M W P) (hb : Bad M W) : P ≠ ⊥ := by
  intro heq
  have hu : D P ≤ 2 * Nat.card P := hp.1
  have hl := hb.defect_ge_three P
  rw [heq, AddSubgroup.card_bot] at hu
  rw [heq] at hl
  omega

theorem MinimalNarrow.join_low (hp : MinimalNarrow M W P) (hb : Bad M W)
    (hj : Narrow M W J) (hn : ¬ P ≤ J) : Low M W (P ⊔ J) := by
  by_contra h
  exact hn ((hp.2 _ inf_le_left (hb.narrow_inf_of_not_low hp.1 hj h)).trans inf_le_right)

theorem MinimalNarrow.le_low (hp : MinimalNarrow M W P) (hb : Bad M W)
    (hl : Low M W L) : P ≤ L :=
  (hp.2 _ inf_le_left (hb.narrow_inf_low hp.1 hl)).trans inf_le_right

variable [Finite E]

theorem Bad.exists_least_low (hb : Bad M W) : ∃ L, LeastLow M W L := by
  obtain ⟨X,hX⟩ := exists_actual hb
  obtain ⟨P,_,hp⟩ := (show Narrow M W X from hb.defect_le hX).minimal
  obtain ⟨J,hJ,hn⟩ := exists_actual_not_ge hb (hp.ne_bot hb)
  exact exists_least_subgroup (Low M W) ⟨P ⊔ J,hp.join_low hb (hb.defect_le hJ) hn⟩
    (fun _ _ => hb.low_inf)

theorem LeastLow.le_join (hl : LeastLow M W L) (hb : Bad M W)
    (hp : MinimalNarrow M W P) (hj : Actual M W J) (hn : ¬ P ≤ J) : L ≤ P ⊔ J :=
  hl.2 _ (hp.join_low hb (hb.defect_le hj) hn)

end SS3
