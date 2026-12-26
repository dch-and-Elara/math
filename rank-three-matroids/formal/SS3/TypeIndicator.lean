import SS3.Realized
import SS3.MinimalPair
import SS3.LowIndex

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [AddCommGroup G]

def InType (W : E → Set G) (L P : AddSubgroup G) (e : E) : Prop :=
  P ≤ periods (W e) ∧ ¬ L ≤ periods (W e)

def Pure (M : Matroid E) (W : E → Set G) (L P : AddSubgroup G) (x : G) : Prop :=
  ∀ y ∈ orbit L x, ∀ e, M.IsNonloop e → y ∈ W e → InType W L P e

variable {M : Matroid E} {W : E → Set G} {L P Q : AddSubgroup G} {x : G}

-- Saturation fills the list of every element that cannot belong to a basis.
private theorem saturated_mem_of_not_isNonloop (hs : Saturated M W) {e : E}
    (he : ¬ M.IsNonloop e) (g : G) : g ∈ W e := by
  classical
  let V (d : E) : Set G := if d = e then univ else W d
  have hWV (d : E) : W d ⊆ V d := by
    by_cases hd : d = e <;> simp [V, hd]
  have hVS : sums M V ⊆ sums M W := by
    rintro s ⟨B, hB, f, hf, hsum⟩
    refine ⟨B, hB, f, fun d hd => ?_, hsum⟩
    have hne : d ≠ e := fun hde => he (hde ▸ hB.indep.isNonloop_of_mem hd)
    simpa only [V, ite_eq_right hne] using hf d hd
  exact hs V hWV hVS e (by simp [V])

/-- In a saturated system, translating inside a pure row by a type period
preserves the entire fibre, including elements outside the ground set. -/
theorem Pure.fibre_eq (h : Pure M W L P x) (hs : Saturated M W) (hle : P ≤ L)
    {y : G} (hy : y ∈ orbit L x) {p : G} (hp : p ∈ P) :
    fibre W (y + p) = fibre W y := by
  have hy' : y + p ∈ orbit L x := by
    apply mem_orbit.mpr
    rw [add_sub_right_comm]
    exact L.add_mem (mem_orbit.mp hy) (hle hp)
  ext e
  change y + p ∈ W e ↔ y ∈ W e
  by_cases he : M.IsNonloop e
  · constructor
    · intro hw
      exact (mem_periods.mp ((h (y + p) hy' e he hw).1 hp) y).mp hw
    · intro hw
      exact (mem_periods.mp ((h y hy e he hw).1 hp) y).mpr hw
  · exact ⟨fun _ => saturated_mem_of_not_isNonloop hs he y,
      fun _ => saturated_mem_of_not_isNonloop hs he (y + p)⟩

theorem Pure.profile_eq (h : Pure M W L P x) (hb : Bad M W) (hle : P ≤ L) :
    ∀ y ∈ orbit L x, ∀ p ∈ P, profile M W (y + p) = profile M W y := by
  intro y hy p hp
  simp only [profile, h.fibre_eq hb.sat hle hy hp]

variable [Finite G]

/-- A row pure for distinct realized types has no label on a nonloop. -/
theorem Pure.no_nonloop_of_distinct_types (hP : Pure M W L P x) (hQ : Pure M W L Q x)
    (hb : Bad M W) (hl : LeastLow M W L)
    (hp : Realized M W L P) (hq : Realized M W L Q) (hne : P ≠ Q) :
    ∀ y ∈ orbit L x, ∀ e, M.IsNonloop e → y ∉ W e := by
  intro y hy e he hw
  obtain ⟨hpJ, hLJ⟩ := hP y hy e he hw
  exact hne (hl.minimal_unique hb hLJ hp.1 hq.1 hpJ (hQ y hy e he hw).1)

theorem Pure.profile_eq_zero_of_distinct_types (hP : Pure M W L P x)
    (hQ : Pure M W L Q x) (hb : Bad M W) (hl : LeastLow M W L)
    (hp : Realized M W L P) (hq : Realized M W L Q) (hne : P ≠ Q) :
    ∀ y ∈ orbit L x, profile M W y = 0 := by
  intro y hy
  have hz : M.eRk (fibre W y) = 0 := by
    apply Matroid.eRk_eq_zero_iff'.mpr
    intro e he
    exact (Matroid.not_isNonloop_iff he.2).mp
      (fun hn => hP.no_nonloop_of_distinct_types hQ hb hl hp hq hne y hy e hn he.1)
  simp [profile, rk, hz]

theorem Pure.restore_eq (h : Pure M W L P x) (hb : Bad M W) (hle : P ≤ L) :
    restore P (profile M W) x = profile M W x := by
  refine le_antisymm ?_ (le_restore P (profile M W) x)
  apply restore_le
  intro p hp
  exact (h.profile_eq hb hle x (mem_orbit_self L x) p hp).le

end SS3
