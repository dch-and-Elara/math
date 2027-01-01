import Extension.TrimMinor
import Extension.Blocks
noncomputable section
open Set Journal.Weights
namespace SS3
variable {E G K : Type*} [Finite E] [AddCommGroup G] [Field K]
  {M : Matroid E} {W : E → Set G}
open scoped Classical

def trimmed (M : Matroid E) (W : E → Set G) :=
  colourTrimMinor (copyMat M W) (copyWeight W)

def offset [Finite G] (M : Matroid E) (W : E → Set G) : G :=
  let : Finite (SS3.Copy W) := finite_copy W (fun _ => Set.toFinite _)
  let A := colourTrim (copyMat M W) (copyWeight W)
  let B := colourTrim A✶ (copyWeight W)
  (∑ e ∈ (Set.toFinite B.E).toFinset, copyWeight W e) -
    ∑ e ∈ (Set.toFinite A.E).toFinset, copyWeight W e

theorem offset_mem [Finite G] (hv : Valid W) (g : G) :
    offset M W + g ∈ basisSums (trimmed M W) (copyWeight W) ↔ g ∈ sums M W := by
  classical
  let : Finite (SS3.Copy W) := finite_copy W (fun _ => Set.toFinite _)
  let A := colourTrim (copyMat M W) (copyWeight W)
  let B := colourTrim A✶ (copyWeight W)
  let a := ∑ e ∈ (Set.toFinite A.E).toFinset, copyWeight W e
  let b := ∑ e ∈ (Set.toFinite B.E).toFinset, copyWeight W e
  change b - a + g ∈ basisSums B✶ (copyWeight W) ↔ _
  rw [basisSums_dual_eq_image B, basisSums_colourTrim A✶,
    basisSums_dual_eq_image A, basisSums_colourTrim,
    sums_eq_basisSums_copyMat M W (fun e _ => hv e),Set.image_image]
  change b - a + g ∈ (fun s => b - (a - s)) '' basisSums (copyMat M W) (copyWeight W) ↔ _
  simp only [sub_sub_eq_add_sub, add_sub_right_comm]
  constructor
  · rintro ⟨s,hs,he⟩
    exact (show s = g from add_left_cancel he) ▸ hs
  · intro hg; exact ⟨g,hg,rfl⟩

omit [AddCommGroup G] in
theorem small_dims (M : Matroid E) (hv : Valid W) (hf : ∀ e, (W e).Finite) :
    rank (trimmed M W) = lowerExcess M W ∧ rank (trimmed M W)✶ = upperExcess M W ∧
    (trimmed M W).E.ncard = upperExcess M W + lowerExcess M W := by
  let : Finite (SS3.Copy W) := finite_copy W hf
  rw [← upperExcess_copy M W hv,lowerExcess_dual_copies M W hv hf]
  exact ⟨(colourTrimMinor_rank_corank _ _).1,(colourTrimMinor_rank_corank _ _).2,
    colourTrimMinor_ncard _ _⟩

variable [Finite G]

theorem LinearModel.small_iff (h : LinearModel M K) (hv : Valid W)
    (g : G) :
    g ∈ sums M W ↔
      ∀ H : AddSubgroup G, H ≠ ⊤ → 2 + quotientSpread M W H ≤ Nat.card (G ⧸ H) →
      let q := QuotientAddGroup.mk' H
      let V := project q W
      offset M V + q g ∈ basisSums (trimmed M V) (copyWeight V) := by
  constructor
  · intro hg H _ _
    apply (offset_mem (hv.project _) _).mpr
    rw [sums_project]
    exact Set.mem_image_of_mem _ hg
  · intro hall
    let S := sums M W
    let H := periods S
    by_contra hn
    have hs : H ≠ ⊤ := by
      intro he
      obtain ⟨s,hs⟩ := sums_nonempty M W hv
      have hm : g - s ∈ H := he ▸ AddSubgroup.mem_top _
      exact hn (by simpa using (mem_periods.mp hm s).mpr hs)
    let q := periodQuotient S
    have hmiss : q g ∉ q '' S := fun hh => hn (mem_image_periodQuotient.mp hh)
    have hlt : (q '' S).ncard < Nat.card (G ⧸ H) := by
      rw [← Set.ncard_univ]
      refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
      exact Set.ssubset_univ_iff.mpr (fun e => hmiss (e.symm ▸ Set.mem_univ _))
    have he := h.spread_le (hv.project q) (fun _ => Set.toFinite _) (projected_aperiodic M W)
    rw [sums_project] at he
    have hd : 2 + quotientSpread M W H ≤ Nat.card (G ⧸ H) := by
      change 2 + spread M (project q W) ≤ _
      change 1 + spread M (project q W) ≤ (q '' S).ncard at he
      omega
    have hx := (offset_mem (M := M) (hv.project q) _).mp (hall H hs hd)
    rw [sums_project] at hx
    exact hmiss hx


/-- For any tested quotient the entire translated support is realized by a small minor. -/
theorem small_support (M : Matroid E) (hv : Valid W) (H : AddSubgroup G)
    (ht : 2 + quotientSpread M W H ≤ Nat.card (G ⧸ H)) :
    let q := QuotientAddGroup.mk' H
    let V := project q W
    let N := trimmed M V
    N.E.ncard + 4 ≤ 2 * Nat.card (G ⧸ H) ∧
    ∀ g : G ⧸ H, offset M V + g ∈ basisSums N (copyWeight V) ↔
      g ∈ q '' sums M W := by
  intro q V N
  constructor
  · have hh := (small_dims M (hv.project q) (fun _ => Set.toFinite _)).2.2
    change N.E.ncard = upperExcess M V + lowerExcess M V at hh
    change 2 + max (upperExcess M V) (lowerExcess M V) ≤ Nat.card (G ⧸ H) at ht
    omega
  · intro g
    rw [offset_mem (hv.project q), sums_project]
end SS3