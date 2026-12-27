import Tower.DetectLabels

namespace Seven.Tower.Primes.Data.PointModel
open Seven.Descent.Global Seven.Tower.Norm
noncomputable section
attribute [local instance] normNumberField

variable {A B U : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
  {D : Data} {l : ℕ} {d : D.K l} {z : L}

theorem invol (Q : Points A B U) (u : U) : Q.σ (Q.σ u) = u := by
  have f (a : A) : Q.σ (Q.i a) = Q.i a := by
    have e := Q.tr (Q.i a)
    rw [Q.ni,map_add] at e
    exact (add_left_cancel e).symm
  have h := congrArg Q.σ (Q.tr u)
  rw [f,Q.tr,map_add] at h
  exact add_left_cancel ((add_comm _ _).trans h) |>.symm

variable (P : PointModel D l z d U) (avoid : ¬ D.good 85121) (hz : originalModel z = 0)
  (hd : d ≠ 0)

private lemma representative {E : Type} [Field E] (c : Sq E) : ∃ a : E, cl a = c := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α:=Eˣ) 2).range c
  exact ⟨a,cl_unit a⟩

include P avoid hz hd in
theorem toBranch (Q : Points A B U) : Nonempty (Branch D l Q) := by
  classical
  have hs : Q.σ P.W = P.W := by
    apply ((P.torsion avoid _).mp ((map_add Q.σ _ _).symm.trans
      ((congrArg Q.σ P.twice).trans (map_zero _)))).resolve_left
    intro h
    apply P.nonzero avoid hz hd
    rw [← invol Q P.W,h,map_zero]
  obtain ⟨a,ha⟩ := Q.fixed _ hs
  obtain ⟨b,hb⟩ := Q.anti _ (hs.trans (eq_neg_of_add_eq_zero_left P.twice))
  let r (u : U) := if u = P.W then D.twistedRoot l z d
    else Classical.choose (representative (P.κ u).toMul)
  have hr (u : U) : cl (r u) = (P.κ u).toMul := by
    by_cases h : u = P.W
    · subst u; rw [P.evaluation]; simp [r]
    · simp only [r,h,ite_false]
      exact Classical.choose_spec (representative (P.κ u).toMul)
  exact ⟨{
    a := a
    b := b
    same := ha.trans hb.symm
    order_two := by rw [ha]; exact P.twice
    divisor := P.divisor
    div_monic := P.monic
    div_dvd := P.divides
    div_inj := P.unique
    empty := P.empty
    full := by rw [ha]; exact P.branch
    norm := fun u => Algebra.norm (D.K l) (r u)
    scale := d^2
    unit := pow_ne_zero _ hd
    at_branch := by
      rw [ha,show r P.W = D.twistedRoot l z d by simp [r],D.twisted_norm l z avoid hz]
      ring
    doubles := by
      intro u
      obtain ⟨x,hx⟩ := (cl_eq (r (u+u))).mp (by rw [hr,P.double_zero]; rfl)
      exact ⟨Algebra.norm (D.K l) x,by rw [hx,map_mul]⟩ }⟩

end
#print axioms toBranch
end Seven.Tower.Primes.Data.PointModel
