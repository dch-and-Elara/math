import SS3.Lattice

namespace SS3

variable {G E : Type*} [AddCommGroup G] [Finite G]
variable {M : Matroid E} {W : E → Set G} {P Q J L : AddSubgroup G}

theorem MinimalNarrow.sup_eq (hp : MinimalNarrow M W P) (hq : MinimalNarrow M W Q)
    (hb : Bad M W) (hl : LeastLow M W L) (hne : P ≠ Q) : P ⊔ Q = L := by
  have hn : ¬ P ≤ Q := fun h => hne (le_antisymm h (hq.2 P h hp.1))
  exact le_antisymm (sup_le (hp.le_low hb hl.1) (hq.le_low hb hl.1))
    (hl.2 _ (hp.join_low hb hq.1 hn))

private theorem MinimalNarrow.exists_distinct [Finite E] (hp : MinimalNarrow M W P)
    (hb : Bad M W) : ∃ Q : AddSubgroup G, MinimalNarrow M W Q ∧ P ≠ Q := by
  obtain ⟨J, hJ, hn⟩ := exists_actual_not_ge hb (hp.ne_bot hb)
  obtain ⟨Q, hQJ, hq⟩ := (show Narrow M W J from hb.defect_le hJ).minimal
  exact ⟨Q, hq, fun h => hn (h.symm ▸ hQJ)⟩

theorem LeastLow.two_minimals [Finite E] (hl : LeastLow M W L) (hb : Bad M W) :
    ∃ P Q : AddSubgroup G, MinimalNarrow M W P ∧ MinimalNarrow M W Q ∧ P ≠ Q := by
  have hL : Narrow M W L := Nat.le_trans hl.1 (by omega)
  obtain ⟨P, _, hp⟩ := hL.minimal
  obtain ⟨Q, hq, hne⟩ := hp.exists_distinct hb
  exact ⟨P, Q, hp, hq, hne⟩

theorem MinimalNarrow.lt_least [Finite E] (hp : MinimalNarrow M W P) (hb : Bad M W)
    (hl : LeastLow M W L) : P < L := by
  obtain ⟨Q, hq, hne⟩ := hp.exists_distinct hb
  refine lt_of_le_of_ne (hp.le_low hb hl.1) fun h => ?_
  have hQP : Q ≤ P := h.symm ▸ hq.le_low hb hl.1
  exact hne (le_antisymm (hp.2 Q hQP hq.1) hQP)

/-- A subgroup omitting the least low subgroup contains at most one minimal narrow subgroup. -/
theorem LeastLow.minimal_unique (hl : LeastLow M W L) (hb : Bad M W) (hn : ¬ L ≤ J)
    (hp : MinimalNarrow M W P) (hq : MinimalNarrow M W Q) (hPJ : P ≤ J) (hQJ : Q ≤ J) :
    P = Q := by
  by_contra hne
  apply hn
  rw [← hp.sup_eq hq hb hl hne]
  exact sup_le hPJ hQJ

/-- Narrowness supplies existence in addition to uniqueness. -/
theorem LeastLow.existsUnique_minimal (hl : LeastLow M W L) (hb : Bad M W)
    (hJ : Narrow M W J) (hn : ¬ L ≤ J) :
    ∃! P : AddSubgroup G, P ≤ J ∧ MinimalNarrow M W P := by
  obtain ⟨P, hPJ, hp⟩ := hJ.minimal
  exact ⟨P, ⟨hPJ, hp⟩, fun _ hQ => hl.minimal_unique hb hn hQ.2 hp hQ.1 hPJ⟩

end SS3
