import Article.Neighbor

namespace Multislice.Change
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1430000
variable {I B P G : Type} [Fintype P] [Fintype B] [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i j k l : I} {b c t : B} {x y : Word I B}
    (D : Change R μ S f a i b c)
local notation "U" => Other R S (μ a) i
local notation "L" => row S i b
local notation "N" => row S i c
local notation "T" => slice S i b
local notation "V" => slice S i c

omit [Fintype B] [Fintype P] in
theorem active_info (m : k∈U) :
    k∈R ∧ k≠i ∧ Full R S (μ a) k :=
  ⟨(mem_filter.mp m).2.1,(mem_erase.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩

theorem exchange (h : D.Maximal x) (mk : k∈D.marks x) (t : B)
    (u : t∈L k) (ne : t≠D.left k) :
    ∃ l∈U, l≠k ∧ x l=t ∧ D.left l=D.left k ∧ D.right l=D.right k ∧ sw x k l∈T := by
  obtain ⟨y,hy,nxy,w⟩ := D.lower_neighbor h mk u ne
  obtain ⟨l,ln,lm,eq,g⟩ := D.lower_marks h mk hy nxy w
  obtain ⟨kU,xk⟩ := D.marked.mp mk
  obtain ⟨lU,yl⟩ := D.marked.mp lm
  obtain ⟨kr,ki,_⟩ := active_info kU
  obtain ⟨lr,li,_⟩ := active_info lU
  have lk : l≠k := fun e => ln (e.symm ▸ mk)
  have kn : k∉D.marks y := by rw [eq];simp [Ne.symm lk]
  have yk : y k=t := by
    have e := (w k ki).resolve_right kn
    rwa [Function.update_self] at e
  have same (j) (n : j≠k) (e : j≠l) : j∈D.marks y ↔ j∈D.marks x := by
    rw [eq];simp [n,e]
  have out (j) (n : j≠k) (e : j≠l) : x j=y j := by
    by_cases p : j=i
    · rw [p,(mem_slice.mp h.1).2,(mem_slice.mp hy).2]
    by_cases a : j∈D.marks y
    · exact (D.marked.mp ((same _ n e).mp a)).2.trans (D.marked.mp a).2.symm
    have b := (w _ p).resolve_right a
    rw [Function.update_of_ne n,D.away p (mt (same _ n e).mpr a)] at b
    exact b.symm
  have diff : x k≠y k := (xk.trans_ne ne.symm).trans_eq yk.symm
  have t1 := D.H.valid.fixed x (mem_slice.mp h.1).1 y (mem_slice.mp hy).1
  obtain ⟨r,s⟩ := two_exchange kr lr lk.symm t1 out diff
  have new_out (j) (n : j≠k) (e : j≠l) : D.replace x j = D.replace y j := by
    simp only [replace,replace,same j n e,out _ n e]
  have kd : D.replace x k ≠ D.replace y k := by
    rw [D.onMark mk,D.away ki kn,yk]
    exact fun d => D.right_not kU (d.symm ▸ u)
  have t2 := D.H.valid.fixed _ (mem_slice.mp (D.maximal_target h)).1 _
    (mem_slice.mp (D.maximal_target g)).1
  have f := (two_exchange kr lr lk.symm t2 new_out kd).1
  rw [D.onMark mk,D.onMark lm] at f
  refine ⟨l,lU,lk,s.trans yk,yl.symm.trans (r.symm.trans xk),f.symm,?_⟩
  have o : sw x k l=y := by
    funext j
    by_cases n : j=k
    · rw [n,sw_left,s]
    by_cases e : j=l
    · rw [e,sw_right,r]
    rw [sw_out _ n e,out _ n e]
  exact o.symm ▸ hy

#print axioms exchange

end
end Multislice.Change
