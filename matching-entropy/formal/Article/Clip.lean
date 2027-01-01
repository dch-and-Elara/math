import Article.Poly

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

def mask (I : Finset E) (f : E→ℝ) := fun e => if e∈I then f e else 0

omit [Fintype E] in
theorem sum_mask {I s : Finset E} (h : s ⊆ I) (x : E→ℝ) :
    ∑ e∈s, mask I x e = ∑ e∈s,x e :=
  sum_congr rfl fun _ hi => ite_eq_left (h hi)

variable (G) {S : Finset V} {z : V}

def clip (hs : S ⊆ G.verts) (hz : z∉S) : Net V E where
  verts := insert z S
  star v := if v=z then G.cut S else G.star v
  even := by
    intro e
    have a : (S.filter (fun v => e∈if v=z then G.cut S else G.star v)) = G.ends S e := by
      refine filter_congr (fun v hv => ?_)
      rw [ite_eq_right (show v≠z by rintro rfl; exact hz hv)]
    have b := card_le_card (G.inside hs e)
    rw [G.active] at b
    rw [filter_insert,a]
    simp only [↓reduceIte,G.crossing]
    split
    next h => rw [card_insert_of_notMem (show z∉G.ends S e from fun m => hz (mem_filter.mp m).1)];omega
    split at b <;> omega

variable (hs : S⊆G.verts) (hz : z∉S)

theorem clip_star {v} (hv : v∈S) : (G.clip hs hz).star v = G.star v := by
  simp [clip,show v≠z by rintro rfl;exact hz hv]

@[simp] theorem clip_root : (G.clip hs hz).star z = G.cut S := by simp [clip]
@[simp] theorem clip_verts : (G.clip hs hz).verts = insert z S := rfl

theorem clip_live (e) : e∈(G.clip hs hz).live ↔ 0 < (G.ends S e).card := by
  rw [live_iff,card_pos]
  constructor
  · rintro ⟨v,hv,k⟩
    rcases mem_insert.mp hv with rfl|b
    · rw [G.clip_root,G.crossing] at k
      exact card_pos.mp (by omega)
    rw [G.clip_star hs hz b] at k
    exact ⟨v,mem_filter.mpr ⟨b,k⟩⟩
  rintro ⟨v,hv⟩
  obtain ⟨a,b⟩ := mem_filter.mp hv
  exact ⟨v,mem_insert_of_mem a,by rw [G.clip_star hs hz a];exact b⟩

theorem clip_cut {T} (a : T⊆S) : (G.clip hs hz).cut T = G.cut T := by
  ext e
  rw [crossing,crossing]
  have k : (G.clip hs hz).ends T e = G.ends T e := by
    refine filter_congr (fun v hv => ?_)
    rw [G.clip_star hs hz (a hv)]
  rw [k]

theorem odd_of_compl {A B : Finset V} (h : A⊆B) (a : Odd A.card) (b : Even B.card) :
    Odd (B \ A).card := by
  rw [card_sdiff_of_subset h,Nat.odd_iff]
  have k := card_le_card h
  have i := Nat.even_iff.mp b
  have j := Nat.odd_iff.mp a
  omega

theorem clip_poly (h : G.Poly x) (o : Odd S.card) (t : ∑ e∈G.cut S,x e=1) :
    (G.clip hs hz).Poly (mask (G.clip hs hz).live x) := by
  let A := G.clip hs hz
  refine ⟨fun e => by unfold mask;split;apply h.nn;exact le_rfl,
    fun e he => ite_eq_right he,?_,?_⟩
  · intro v hv
    rw [sum_mask (A.star_sub hv)]
    rcases mem_insert.mp hv with rfl|u
    · rw [G.clip_root];exact t
    rw [G.clip_star hs hz u];exact h.degree v (hs u)
  have k : Even A.verts.card := by
    rw [show A.verts=insert z S from rfl,card_insert_of_notMem hz]
    exact o.add_odd (by decide : Odd 1)
  have s : ∀ T⊆S, Odd T.card → 1 ≤ ∑ e∈A.cut T,x e := by
    intro T a j
    rw [G.clip_cut hs hz a];exact h.odd T (a.trans hs) j
  intro T a j
  rw [sum_mask (A.cut_sub a)]
  by_cases b : z∈T
  · rw [←A.complement a]
    apply s _ _ (odd_of_compl a j k)
    intro v hv
    have u := mem_sdiff.mp hv
    exact (mem_insert.mp u.1).resolve_left (by rintro rfl;exact u.2 b)
  apply s _ _ j
  exact fun v hv => (mem_insert.mp (a hv)).resolve_left (by rintro rfl;exact b hv)


end Net
end
end MatchingEntropy
