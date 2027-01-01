import Article.Complete

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} {v : V}

theorem two_ends {v} {e} (k : v∈G.verts) (a : e∈G.star v) :
    ∃ w∈G.verts.erase v,G.ends G.verts e={v,w} := by
  let t := G.ends G.verts e
  have h : t.card=2 := (G.active _).trans (ite_eq_left (G.star_sub k a))
  have d : v∈t := mem_filter.mpr ⟨k,a⟩
  obtain ⟨w,b⟩ := card_eq_one.mp (show (t.erase v).card=1 by
    rw [card_erase_of_mem d,h])
  have r := mem_erase.mp (show w∈t.erase v by simp [b])
  exact ⟨w,mem_erase.mpr ⟨r.1,(mem_filter.mp r.2).1⟩,by rw [←b,insert_erase d]⟩

theorem Simple.degree (s : G.Simple) (k : v∈G.verts) :
    (G.star v).card ≤ G.verts.card-1 := by
  have a : G.star v ⊆ G.live := G.star_sub k
  let : Nonempty V := ⟨v⟩
  choose! f u w using fun e he => two_ends k (e:=e) he
  have i : Set.InjOn f ↑(G.star v) := by
    intro e he j hj t
    exact s _ (a he) _ (a hj) (by rw [w e he,w j hj,t])
  rw [←card_erase_of_mem k,←card_image_iff.mpr i]
  exact card_le_card (image_subset_iff.mpr u)

theorem equal_size {M N} (h : G.Perfect M) (k : G.Perfect N) : M.card=N.card := by
  have := G.size h;have := G.size k;omega

theorem Simple.apart (s : G.Simple) {M N} (h : G.Perfect M) (k : G.Perfect N)
    (d : M≠N) : 2≤(M \ N).card := by
  have m := equal_size h k
  have b := card_sdiff_add_card_inter M N
  have c := card_sdiff_add_card_inter N M
  rw [inter_comm] at c
  have p : 0 < (M \ N).card := by
    by_contra! a
    exact d (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) m.ge)
  by_contra! z
  obtain ⟨e,t⟩ := card_eq_one.mp (show (M \ N).card=1 by omega)
  obtain ⟨i,r⟩ := card_eq_one.mp (show (N \ M).card=1 by omega)
  have l := mem_sdiff.mp (show e∈M \ N by rw [t];simp)
  have q := mem_sdiff.mp (show i∈N \ M by rw [r];simp)
  have eq : G.ends G.verts e=G.ends G.verts i := by
    ext v
    rw [ends,ends,mem_filter,mem_filter]
    apply and_congr_right
    intro hv
    have g : ((M ∩ G.star v) \ (N ∩ G.star v)).card =
        ((N ∩ G.star v) \ (M ∩ G.star v)).card := by
      rw [card_sdiff,card_sdiff,h.2 _ hv,k.2 _ hv,inter_comm (M∩G.star v)]
    have u (X Y : Finset E) : (X∩G.star v) \ (Y∩G.star v)=(X \ Y)∩G.star v := by
      ext;simp;tauto
    rw [u,u,t,r] at g
    by_cases a : e∈G.star v <;> by_cases b : i∈G.star v <;>
      simp [a,b,singleton_inter_of_notMem] at g ⊢
  have y := s _ (h.1 l.1) _ (k.1 q.1) eq
  exact l.2 (y ▸ q.1)

theorem Simple.unique (s : G.Simple) (b : G.verts.card≤4) {M N} (h : G.Perfect M)
    (k : G.Perfect N) {e} (i : e∈M) (j : e∈N) : M=N := by
  by_contra d
  have u := s.apart h k d
  have w := card_sdiff_add_card_inter M N
  have m := G.size h
  have z := card_pos.mpr (show (M∩N).Nonempty from ⟨e,mem_inter.mpr ⟨i,j⟩⟩)
  omega

end Net
end
end MatchingEntropy
