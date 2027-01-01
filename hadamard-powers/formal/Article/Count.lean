import Article.Circles

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

theorem same_rectangle {c d : Mark I} (p : 0<q)
    (a : c∈marks q o) (b : d∈marks q o) (k : family c=family d) : c.2=d.2 := by
  have e : c.1 ∈ family d := k ▸ (show c.1∈family c from base_mem _ _ _)
  have z : On (-1) := by simp [On]
  obtain ⟨y,_,g⟩ := (show twist c.1 c.2.1 c.2.2 (-1)∈Orbit c.1 d.2.1 d.2.2 from by
    rw [Orbit.same e]
    change _∈family d
    rw [←k]
    exact ⟨_,z,rfl⟩)
  have u := twist_distinct a.1.torus.on a.2.1 p b.2.1 g.symm (by norm_num)
  exact Prod.ext u.1 u.2

theorem each_circle (p : 0<q) (n : Fintype.card I=2*q)
    {c : Mark I} (a : c∈marks q o) :
    (((finite_marks p o).toFinset.filter fun d => family d=family c).card=q) := by
  conv_rhs => rw [←root_count p]
  symm
  refine card_bij (fun z _ => (twist c.1 c.2.1 c.2.2 z,c.2)) ?_ ?_ ?_
  · intro z hz
    have t := (root_iff p).mp hz
    have u := root_unit p On.one t
    refine mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨(a.1.point p n a.2 u).mpr t,
      a.1.shift a.2 p t⟩,?_⟩
    exact Orbit.same (show twist c.1 c.2.1 c.2.2 z∈family c from ⟨z,u,rfl⟩)
  · exact fun x _ y _ h => twist_inj a.1.torus.on a.2.1 p (congrArg Prod.fst h)
  intro d hd
  obtain ⟨g,e⟩ := mem_filter.mp hd
  have b := (Set.Finite.mem_toFinset _).mp g
  have k := same_rectangle p b a e
  have u : d.1∈family c := by rw [←e];exact base_mem _ _ _
  obtain ⟨z,t,r⟩ := u
  have j := (a.1.point p n a.2 t).mp (by rw [r];exact b.1)
  exact ⟨z,(root_iff p).mpr j,Prod.ext r k.symm⟩

theorem circle_count (p : 0<q) (n : Fintype.card I=2*q) (o : I) :
    (marks q o).ncard = (circles q o).ncard*q := by
  let L := (finite_marks p o).toFinset
  let T := (finite_circles p o).toFinset
  have k : Set.MapsTo (family (I:=I)) ↑L ↑T := by
    intro c h
    exact (Set.Finite.mem_toFinset _).mpr ⟨c,(Set.Finite.mem_toFinset _).mp h,rfl⟩
  rw [Set.ncard_eq_toFinset_card _ (finite_marks p o),
    Set.ncard_eq_toFinset_card _ (finite_circles p o)]
  change L.card=T.card*q
  rw [card_eq_sum_card_fiberwise k]
  have t (s) (hs : s∈T) : (L.filter fun b => family b=s).card=q := by
    obtain ⟨c,a,rfl⟩ := (Set.Finite.mem_toFinset _).mp hs
    exact each_circle p n a
  rw [sum_congr rfl t,sum_const,smul_eq_mul]

theorem seed_limit (p : 0<q) (o : I) :
    (seeds q o).ncard ≤ q^((Fintype.card I-1)^2) := by
  let S := (finite_seeds p o).toFinset
  let J := (univ : Finset I).erase o
  let f (x : S) : J×J→(roots q) :=
    fun a => ⟨x.val a.1.val a.2.val,(root_iff p).mpr
      (((finite_seeds p o).mem_toFinset.mp x.property).powers _ _)⟩
  have k : Function.Injective f := by
    intro x y t
    have a := (finite_seeds p o).mem_toFinset.mp x.property
    have b := (finite_seeds p o).mem_toFinset.mp y.property
    apply Subtype.ext
    ext i j : 2
    by_cases u : i=o
    · rw [u,a.torus.row,b.torus.row]
    by_cases v : j=o
    · rw [v,a.torus.col,b.torus.col]
    exact congrArg Subtype.val (congrFun t
      (⟨i,mem_erase.mpr ⟨u,mem_univ _⟩⟩,⟨j,mem_erase.mpr ⟨v,mem_univ _⟩⟩))
  rw [Set.ncard_eq_toFinset_card _ (finite_seeds p o)]
  simpa only [S,J,Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,root_count p,
    card_erase_of_mem (mem_univ _),card_univ,sq] using Fintype.card_le_of_injective f k
#print axioms circle_count

end
end PhasePowers
