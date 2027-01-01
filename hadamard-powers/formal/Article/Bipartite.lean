import Article.Nine

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

namespace Four


def side (p : Perm) := univ.image fun i => p*switch i

@[simp] theorem side_card (p) : (side p).card=3 := by
  rw [side,card_image_iff.mpr (by
    intro i _ j _ g;exact (switches i j).mp (mul_left_cancel g)),card_univ];rfl

theorem in_side {p r} : r∈side p ↔ ∃ i,p*switch i=r := by simp [side]

theorem neg_sign {p r} (k : r∈side p) : Equiv.Perm.sign r= -Equiv.Perm.sign p := by
  obtain ⟨i,rfl⟩ := in_side.mp k
  rw [Equiv.Perm.sign_mul,switch_sign,mul_neg_one]

theorem differs {p r} (k : r∈side p) : Equiv.Perm.sign r≠Equiv.Perm.sign p := by
  rw [neg_sign k]
  intro e
  have g : (-1:ℤˣ)*Equiv.Perm.sign p=1*Equiv.Perm.sign p := by rw [neg_one_mul,e,one_mul]
  exact (by decide : (-1:ℤˣ)≠1) (mul_right_cancel g)

theorem cover (p : Perm) :
    Disjoint (side p) (side (p*switch 0)) ∧ side p ∪ side (p*switch 0)=univ := by
  have d : Disjoint (side p) (side (p*switch 0)) := by
    apply disjoint_left.mpr
    intro i h b
    have k := neg_sign b
    rw [Equiv.Perm.sign_mul,switch_sign,mul_neg_one,neg_neg] at k
    exact differs h k
  refine ⟨d,eq_of_subset_of_card_le (subset_univ _) ?_⟩
  rw [card_union_of_disjoint d,side_card,side_card,card_univ,Fintype.card_perm]
  decide

theorem side_iff (p r : Perm) : r∈side p ↔ Equiv.Perm.sign r≠Equiv.Perm.sign p := by
  refine ⟨differs,fun h => ?_⟩
  have b : r∈side p ∪ side (p*switch 0) := by rw [(cover p).2];simp
  refine (mem_union.mp b).resolve_right (fun d => h ?_)
  rw [neg_sign d,Equiv.Perm.sign_mul,switch_sign,mul_neg_one,neg_neg]

def Join (p r : Perm) := p≠r ∧ ∃ C∈circles 2 (none:Ix), signMatrix p∈C ∧ signMatrix r∈C

theorem joins (p r : Perm) : Join p r ↔ r∈side p := by
  constructor
  · rintro ⟨e,C,⟨a,h,rfl⟩,u,v⟩
    have t : Admissible 2 none (signMatrix p) a.2.1 a.2.2 := by
      obtain ⟨z,c,w⟩ := u
      have j := (h.1.point (by decide) num h.2 c).mp (by rw [w];exact seed p)
      rw [←w]
      exact h.1.shift h.2 (by decide) j
    obtain ⟨x,m⟩ := decomp t.1.Rsize t.1.first
    obtain ⟨y,n⟩ := decomp t.1.Ssize t.1.initial
    rw [m,n] at t
    have w := unique_pair p _ _ t
    change signMatrix r∈Orbit a.1 a.2.1 a.2.2 at v
    rw [←Orbit.same u,m,n,w] at v
    obtain ⟨z,g,k⟩ := v
    have d := ((seed p).point (by decide) num (all_pairs p x) g).mp (by rw [k];exact seed r)
    rcases sq_eq_one_iff.mp d with b|b
    · rw [b,twist_one] at k;exact (e (perm_inj k)).elim
    rw [b,flip] at k
    exact in_side.mpr ⟨x,perm_inj k⟩
  intro a
  have y : p≠r := fun h => differs a (congrArg _ h.symm)
  obtain ⟨x,rfl⟩ := in_side.mp a
  exact ⟨y,_,⟨mark (p,x),⟨seed p,all_pairs p x⟩,rfl⟩,
    base_mem _ _ _, -1,by simp [On],flip p x⟩

theorem k33 (p r : Perm) : Join p r ↔ Equiv.Perm.sign r≠Equiv.Perm.sign p :=
  (joins _ _).trans (side_iff _ _)

end Four
end
end PhasePowers
