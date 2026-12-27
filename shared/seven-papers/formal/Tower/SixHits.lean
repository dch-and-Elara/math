import Tower.PlaneLift

namespace Seven.Tower
open Height PlaneLift Seven.Characters Seven.Tower.Norm
noncomputable section
variable {T : Type} [AddCommGroup T] {m : ℕ}
  {S : Cube (m+2) → Type} [∀ i, AddCommGroup (S i)]
  (D : Components S T) (labels : V →+ T)

/-- The six double covers of interest need only be represented somewhere
in the two-torsion. Independence, compatible lifts, and their sum are derived. -/
structure SixHits : Prop where
  a₁ : Hit (D.res (headChar m 1 0)) (labels (0,1,0))
  a₂ : Hit (D.res (headChar m 1 0)) (labels (0,0,1))
  b₁ : Hit (D.res (headChar m 0 1)) (labels (1,0,0))
  b₂ : Hit (D.res (headChar m 0 1)) (labels (0,0,1))
  c₁ : Hit (D.res (headChar m 1 1)) (labels (1,0,0))
  c₂ : Hit (D.res (headChar m 1 1)) (labels (0,1,0))

namespace SixHits
lemma aligned {A : Type} [AddCommGroup A] (r : A →+ T) (e : Height.Plane ≃+ A)
    (hi : Function.Injective labels) (p q : V)
    (hp : Hit r (labels p)) (hq : Hit r (labels q))
    (p0 : p ≠ 0) (q0 : q ≠ 0) (pq : p+q ≠ 0) :
    ∃ b : Height.Plane ≃+ A, ∀ x y : Height.Bit,
      r (b (lift2 x,lift2 y)) = labels (x.val • p + y.val • q) := by
  have nz (z : V) (hz : z ≠ 0) : labels z ≠ 0 := fun h => hz (hi (h.trans (map_zero labels).symm))
  obtain ⟨b,hu,hv⟩ := align e r _ _ hp hq (nz _ p0) (nz _ q0) (by rw [← map_add]; exact nz _ pq)
  refine ⟨b,fun x y => ?_⟩
  rw [show (lift2 x,lift2 y) = x.val • u + y.val • v by
    fin_cases x <;> fin_cases y <;> decide]
  rw [map_add,map_add,map_nsmul,map_nsmul,map_nsmul,map_nsmul,hu,hv,
    map_add,map_nsmul,map_nsmul]

lemma mergeFormula (w : HalfCoordinates) :
    (w.1.1.val • (0,1,0) + w.1.2.val • (0,0,1) : V) +
    ((w.2.1.1.val • (1,0,0) + w.2.1.2.val • (0,0,1)) +
     (w.2.2.1.val • (1,0,0) + w.2.2.2.val • (0,1,0))) = merge w := by
  ext <;> simp [merge,nsmul_eq_mul]

variable {D labels} (R : SixHits D labels)
include R in
theorem lift (P : PairData D) (hi : Function.Injective labels)
    (planes : ∀ a, special a → Nonempty (Height.Plane ≃+ S a))
    (rest : ∀ a, ¬ special a → ∀ x : S a, (2:ℕ) • x = 0) :
    Nonempty (Height.Transfer (m+2) T (twoKer T)) := by
  obtain ⟨e⟩ := planes _ (headChar_special 1 0 (by decide))
  obtain ⟨f⟩ := planes _ (headChar_special 0 1 (by decide))
  obtain ⟨g⟩ := planes _ (headChar_special 1 1 (by decide))
  obtain ⟨a,ha⟩ := aligned labels _ e hi _ _ R.a₁ R.a₂ (by decide) (by decide) (by decide)
  obtain ⟨b,hb⟩ := aligned labels _ f hi _ _ R.b₁ R.b₂ (by decide) (by decide) (by decide)
  obtain ⟨c,hc⟩ := aligned labels _ g hi _ _ R.c₁ R.c₂ (by decide) (by decide) (by decide)
  refine ⟨(P.assemble a b c).transfer labels (P.doubled a b c rest) ?_ hi⟩
  intro w
  simp only [PairData.assemble,AddMonoidHom.coprod_apply,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,encode,ha,hb,hc,← map_add,mergeFormula]

end SixHits
end
#print axioms SixHits.lift
end Seven.Tower
