import Extension.Copies
import Extension.Linear
import Apps.Symmetric

/-! The two colour statistics before taking periods. -/
open Set
noncomputable section
namespace SS3
variable {E G K : Type*} {M : Matroid E} {W : E → Set G}

/-- The least number of occurrences forced into the colour g. -/
def mandatory (M : Matroid E) (W : E → Set G) (g : G) : ℕ :=
  rank M - rk M {e | ∃ h ∈ W e, h ≠ g}

def upperExcess (M : Matroid E) (W : E → Set G) := mass M W - rank M

def lowerExcess (M : Matroid E) (W : E → Set G) :=
  rank M - ∑ᶠ g, mandatory M W g

def spread (M : Matroid E) (W : E → Set G) :=
  max (upperExcess M W) (lowerExcess M W)

theorem LinearModel.copies [Field K] (h : LinearModel M K) (W : E → Set G) :
    LinearModel (copyMat M W) K := by
  obtain ⟨n,v,hv⟩ := h
  refine ⟨n,v ∘ copyProj W,fun X => ?_⟩
  rw [rk_copyMat, ← hv, Set.image_comp]

theorem upperExcess_copy (M : Matroid E) (W : E → Set G) (hv : Valid W) :
    upperExcess (copyMat M W) (fun x => {copyWeight W x}) = upperExcess M W := by
  rw [upperExcess, mass_copyMat, rank_copyMat M W (fun e _ => hv e)]
  rfl

theorem lowerExcess_copy (M : Matroid E) (W : E → Set G) (hv : Valid W) :
    lowerExcess (copyMat M W) (fun x => {copyWeight W x}) = lowerExcess M W := by
  have hr := rank_copyMat M W (fun e _ => hv e)
  have he (g : G) : mandatory (copyMat M W) (fun x => {copyWeight W x}) g = mandatory M W g := by
    have hs : {x | ∃ h ∈ ({copyWeight W x} : Set G), h ≠ g} =
        (fibre (fun x => {copyWeight W x}) g)ᶜ := by
      ext x
      simp [fibre,ne_comm]
    unfold mandatory
    rw [hr,hs,← rk_copyMat_ground_sdiff_fibre M W g, Set.sdiff_eq_compl_inter, rk, rk,
      Matroid.eRk_inter_ground]
  rw [lowerExcess,hr,finsum_congr he]
  rfl

variable [Finite E]

theorem colour_dual_identity (M : Matroid E) (w : E → G) (g : G) :
    rk M✶ (fibre (fun e => {w e}) g) + mandatory M (fun e => {w e}) g =
      (fibre (fun e => {w e}) g ∩ M.E).ncard := by
  let A := fibre (fun e => {w e}) g
  have hs : {e | ∃ h ∈ ({w e} : Set G), h ≠ g} = Aᶜ := by
    ext e
    simp [A,fibre,ne_comm]
  have hd := congrArg ENat.toNat (M.eRk_dual_add_eRank' A)
  rw [ENat.toNat_add (M✶.isRkFinite_set _).eRk_lt_top.ne
        (M.eRank_ne_top_iff.mpr inferInstance),
      ENat.toNat_add (M.isRkFinite_set _).eRk_lt_top.ne
        (Set.toFinite _).encard_lt_top.ne,
      Set.sdiff_eq_compl_inter, Matroid.eRk_inter_ground, ← Set.ncard_def] at hd
  have hr : rk M Aᶜ ≤ rank M := by
    simpa [rk, rank, Matroid.eRk_univ_eq] using rk_mono M (subset_univ Aᶜ)
  change rk M✶ A + rank M = rk M Aᶜ + (A ∩ M.E).ncard at hd
  rw [mandatory,hs]
  change rk M✶ A + _ = (A ∩ M.E).ncard
  omega

theorem lowerExcess_single (M : Matroid E) (w : E → G) :
    lowerExcess M (fun e => {w e}) = upperExcess M✶ (fun e => {w e}) := by
  classical
  let T := (Set.toFinite M.E).toFinset
  let F (g : G) := fibre (fun e => {w e}) g
  let a (g : G) := rk M✶ (F g)
  let b (g : G) := mandatory M (fun e => {w e}) g
  have h (g : G) : a g + b g = (T.filter fun e => w e = g).card := by
    have hg : F g ∩ M.E = ((T.filter fun e => w e = g) : Set E) := by
      ext e
      simp [F, fibre, T, eq_comm, and_comm]
    change rk M✶ _ + mandatory _ _ _ = _
    rw [colour_dual_identity,hg,Set.ncard_coe_finset]
  have hs (g : G) (hg : g ∉ T.image w) : a g = 0 ∧ b g = 0 := by
    have hx : (T.filter fun e => w e = g) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun e he hw => hg (Finset.mem_image.mpr ⟨e,he,hw⟩)
    have ht := h g
    rw [hx, Finset.card_empty] at ht
    omega
  have ha : Function.support a ⊆ (T.image w : Set G) :=
    fun g hg => by by_contra hn; exact hg (hs g hn).1
  have hb : Function.support b ⊆ (T.image w : Set G) :=
    fun g hg => by by_contra hn; exact hg (hs g hn).2
  have ht : (∑ᶠ g, a g) + (∑ᶠ g, b g) = M.E.ncard := by
    rw [finsum_eq_sum_of_support_subset _ ha, finsum_eq_sum_of_support_subset _ hb,
      ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun g _ => h g)).trans
      ((Finset.card_eq_sum_card_fiberwise fun e he => Finset.mem_image_of_mem w he).symm.trans
        (Set.ncard_eq_toFinset_card _ _).symm)
  have hr := rank_add_dual_rank M
  change rank M - (∑ᶠ g, b g) = (∑ᶠ g, a g) - rank M✶
  omega

theorem lowerExcess_dual_copies (M : Matroid E) (W : E → Set G) (hv : Valid W)
    (hf : ∀ e, (W e).Finite) :
    lowerExcess M W = upperExcess (copyMat M W)✶ (fun x => {copyWeight W x}) := by
  let : Finite (Copy W) := finite_copy W hf
  exact (lowerExcess_copy M W hv).symm.trans (lowerExcess_single _ _)

end SS3
