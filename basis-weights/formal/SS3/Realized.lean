import SS3.Lattice

namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite G]

/-- A minimal narrow subgroup lying in an actual period that does not contain `L`. -/
def Realized (M : Matroid E) (W : E → Set G) (L P : AddSubgroup G) : Prop :=
  MinimalNarrow M W P ∧ ∃ J, Actual M W J ∧ ¬ L ≤ J ∧ P ≤ J

variable {M : Matroid E} {W : E → Set G} {L P : AddSubgroup G}

theorem Realized.exists_partial (hp : Realized M W L P) (hb : Bad M W) :
    ∃ z ∈ core P (sums M W), z ∉ core L (sums M W) := by
  obtain ⟨J, hJ, hLJ, hPJ⟩ := hp.2
  obtain ⟨z, hz, hzL⟩ := realization_core hb hJ hLJ
  exact ⟨z, core_antitone (sums M W) hPJ hz, hzL⟩

variable [Finite E]

theorem LeastLow.exists_realized_missing (hl : LeastLow M W L) (hb : Bad M W)
    {X : AddSubgroup G} (hx : X ≠ ⊥) (hle : X ≤ L) :
    ∃ P, Realized M W L P ∧ ¬ X ≤ P := by
  obtain ⟨J, hJ, hXJ⟩ := exists_actual_not_ge hb hx
  have hNarrow : Narrow M W (J ⊓ L) := hb.narrow_inf_low (hb.defect_le hJ) hl.1
  obtain ⟨P, hP, hp⟩ := hNarrow.minimal
  have hPJ : P ≤ J := hP.trans inf_le_left
  exact ⟨P, ⟨hp, J, hJ, fun hLJ => hXJ (hle.trans hLJ), hPJ⟩,
    fun hXP => hXJ (hXP.trans hPJ)⟩

theorem LeastLow.two_realized (hl : LeastLow M W L) (hb : Bad M W) :
    ∃ P Q, Realized M W L P ∧ Realized M W L Q ∧ P ≠ Q := by
  have hL : L ≠ ⊥ := by
    intro he
    have hLow : defect (sums M W) (profile M W) L ≤ Nat.card L := hl.1
    have hDefect := hb.defect_ge_three L
    rw [he, AddSubgroup.card_bot] at hLow
    rw [he] at hDefect
    omega
  obtain ⟨P, hp, _⟩ := hl.exists_realized_missing hb hL le_rfl
  obtain ⟨Q, hq, hPQ⟩ :=
    hl.exists_realized_missing hb (hp.1.ne_bot hb) (hp.1.le_low hb hl.1)
  exact ⟨P, Q, hp, hq, fun he => hPQ he.le⟩

/-- Each occupied point of a partial `L`-coset belongs to a realized core. -/
theorem Bad.exists_realized_cover (hb : Bad M W) {z : G}
    (hz : z ∈ sums M W \ core L (sums M W)) :
    ∃ P, Realized M W L P ∧ z ∈ core P (sums M W) := by
  obtain ⟨J, hJ, hzJ⟩ := every_sum_covered hb hz.1
  have hLJ : ¬ L ≤ J := fun h => hz.2 (core_antitone (sums M W) h hzJ)
  obtain ⟨P, hPJ, hp⟩ := (show Narrow M W J from hb.defect_le hJ).minimal
  exact ⟨P, ⟨hp, J, hJ, hLJ, hPJ⟩, core_antitone (sums M W) hPJ hzJ⟩

end SS3
