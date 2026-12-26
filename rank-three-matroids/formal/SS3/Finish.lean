import SS3.PureHigh
import SS3.PurePair
import SS3.DipPair
import SS3.HighTriple
import SS3.PrimeBound

/-! Closing the obstruction and returning to the original period quotient. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {P L : AddSubgroup G}
variable {a b c : E} {x y z : G}

private theorem pure_high (hb : Bad M W) (hl : LeastLow M W L) (hp : Realized M W L P)
    (hd : ¬ ∃ t, Dip M W L P t) (hB : M.IsBase ({a,b,c} : Set E))
    (hx : x ∈ W a) (hy : y ∈ W b) (hz : z ∈ W c)
    (hn : x+y+z ∉ core L (sums M W)) (h : Pure M W L P x) :
    ∀ t ∈ orbit L x, 2 ≤ profile M W t := by
  have hm : ∃ u ∈ orbit L x, u ∉ W a := by
    by_contra! ha
    apply hn
    intro l hmem
    have hxl := ha (x+l) (by simpa only [mem_orbit,add_sub_cancel_left])
    rw [add_right_comm (x+y) z l,add_right_comm x y l]
    exact triple_base_sum_mem_sums hb.rank_eq hB hxl hy hz
  obtain ⟨u,hu,hmu⟩ := hm
  exact h.two_of_variation hb hl hp hd (hB.indep.isNonloop_of_mem (by simp)) hx hu hmu

private theorem two_pure_absurd (hb : Bad M W) (hl : LeastLow M W L)
    (hp : Realized M W L P) (hd : ¬ ∃ t, Dip M W L P t)
    (hB : M.IsBase ({a,b,c} : Set E)) (hx : x ∈ W a) (hy : y ∈ W b) (hz : z ∈ W c)
    (hc : InType W L P c) (hn : x+y+z ∉ core L (sums M W))
    (h1 : Pure M W L P x) (h2 : Pure M W L P y) : False := by
  have hB' : M.IsBase ({b,a,c} : Set E) := by rwa [insert_comm]
  have hx2 := pure_high hb hl hp hd hB hx hy hz hn h1
  have hy2 := pure_high hb hl hp hd hB' hy hx hz (by rwa [add_comm y x]) h2
  by_cases h3 : Pure M W L P z
  · have hbc : M.IsBase ({c,a,b} : Set E) := by rwa [insert_comm c a,pair_comm c b]
    have hz2 := pure_high hb hl hp hd hbc hz hx hy
      (by rwa [add_assoc,add_comm z (x+y)]) h3
    exact hn (high_triple hb hB hx hy hz hx2 hy2 (hz2 z (mem_orbit_self _ _)))
  obtain ⟨t,ht,hct,ht2⟩ := hc.cross hb hl hp (hB.indep.isNonloop_of_mem (by simp)) hz h3
  have ht' := high_triple hb hB hx hy hct hx2 hy2 ht2
  apply hn
  apply (mem_periods.mp (le_periods_core L (sums M W) (mem_orbit.mp ht)) (x+y+z)).mp
  simpa only [add_assoc,add_sub_cancel] using ht'

theorem Realized.exists_dip (hp : Realized M W L P) (hb : Bad M W) (hl : LeastLow M W L) :
    ∃ t, Dip M W L P t := by
  by_contra hd
  obtain ⟨a,b,c,x,y,z,hB,hx,hy,hz,ha,hb',hc,hn⟩ := hp.triple hb hl
  have hac : M.IsBase ({a,c,b} : Set E) := by rwa [pair_comm c b]
  have hbc : M.IsBase ({b,c,a} : Set E) := by rwa [pair_comm c a,insert_comm b a]
  have hnac : x+z+y ∉ core L (sums M W) := by rwa [add_right_comm]
  have hnbc : y+z+x ∉ core L (sums M W) := by rwa [add_comm (y+z) x,← add_assoc]
  rcases pure_pair hb hl hp hB hx hy hz hc hn with h1 | h2
  · rcases pure_pair hb hl hp hbc hy hz hx ha hnbc with h2 | h3
    · exact two_pure_absurd hb hl hp hd hB hx hy hz hc hn h1 h2
    · exact two_pure_absurd hb hl hp hd hac hx hz hy hb' hnac h1 h3
  · rcases pure_pair hb hl hp hac hx hz hy hb' hnac with h1 | h3
    · exact two_pure_absurd hb hl hp hd hB hx hy hz hc hn h1 h2
    · exact two_pure_absurd hb hl hp hd hbc hy hz hx ha hnbc h2 h3

theorem no_bad (hb : Bad M W) : False := by
  obtain ⟨L,hl⟩ := hb.exists_least_low
  obtain ⟨P,Q,a,b,ha,hc,hne,hi⟩ := hl.only_two_if_all_dip hb (fun _ hp => hp.exists_dip hb hl)
  exact ha.pair_impossible hc hb hl hne hi

/-- Schrijver–Seymour in rank at most three, for abstract finite matroids and
finite abelian weight groups. Empty weight sets are permitted. -/
theorem schrijverSeymour_rank_le_three (M : Matroid E) (W : E → Set G) (hr : rank M ≤ 3) :
    Bound M W :=
  bound_of_no_bad_on_period_quotient M W hr (fun _ _ hb => no_bad hb)

end SS3
