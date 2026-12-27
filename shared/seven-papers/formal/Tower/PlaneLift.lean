import Tower.SeedTransport

namespace Seven.Tower.PlaneLift
open Height
noncomputable section

def u : Height.Plane := (2,0)
def v : Height.Plane := (0,2)

lemma killed_two (x : Height.Plane) (h : (2:ℕ) • x = 0) :
    x = 0 ∨ x = u ∨ x = v ∨ x = u+v := by
  obtain ⟨a,b⟩ := x
  fin_cases a <;> fin_cases b <;> revert h <;> decide

lemma four (x : Height.Plane) : (4:ℕ) • x = 0 := by
  obtain ⟨a,b⟩ := x
  fin_cases a <;> fin_cases b <;> decide

lemma halves (x : Height.Plane) (h : (2:ℕ) • x = 0) :
    ∃ y : Height.Plane, (2:ℕ) • y = x := by
  rcases killed_two x h with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide⟩
  · exact ⟨(1,0),by decide⟩
  · exact ⟨(0,1),by decide⟩
  · exact ⟨(1,1),by decide⟩

variable {A T : Type} [AddCommGroup A] [AddCommGroup T]

def Hit (r : A →+ T) (t : T) : Prop := ∃ x : A, (2:ℕ) • x = 0 ∧ r x = t

theorem align (e : Height.Plane ≃+ A) (r : A →+ T) (p q : T)
    (hp : Hit r p) (hq : Hit r q) (p0 : p ≠ 0) (q0 : q ≠ 0) (pq : p+q ≠ 0) :
    ∃ b : Height.Plane ≃+ A, r (b u) = p ∧ r (b v) = q := by
  obtain ⟨x,hx,hpx⟩ := hp
  obtain ⟨y,hy,hqy⟩ := hq
  obtain ⟨a,ha⟩ := halves (e.symm x) (by rw [← map_nsmul,hx,map_zero])
  obtain ⟨b,hb⟩ := halves (e.symm y) (by rw [← map_nsmul,hy,map_zero])
  let L := (Plane.cyclic a (four a)).coprod (Plane.cyclic b (four b))
  have h₁ : L u = e.symm x := by
    change (2:ZMod 4).val • a + (0:ZMod 4).val • b = _
    rw [show (2:ZMod 4).val = 2 by decide,ZMod.val_zero,zero_smul,add_zero,ha]
  have h₂ : L v = e.symm y := by
    change (0:ZMod 4).val • a + (2:ZMod 4).val • b = _
    rw [show (2:ZMod 4).val = 2 by decide,ZMod.val_zero,zero_smul,zero_add,hb]
  have small (z : Height.Plane) (hz : (2:ℕ) • z = 0) (hl : L z = 0) : z = 0 := by
    have h := congrArg (fun w => r (e w)) hl
    rcases killed_two z hz with rfl|rfl|rfl|rfl
    · rfl
    · simp only [h₁,AddEquiv.apply_symm_apply,hpx,map_zero] at h
      exact (p0 h).elim
    · simp only [h₂,AddEquiv.apply_symm_apply,hqy,map_zero] at h
      exact (q0 h).elim
    · simp only [map_add,h₁,h₂,AddEquiv.apply_symm_apply,hpx,hqy,map_zero] at h
      exact (pq h).elim
  have ker (z : Height.Plane) (h : L z = 0) : z = 0 := by
    apply small _ _ h
    apply small
    · rw [← mul_smul]; exact four z
    rw [map_nsmul,h,smul_zero]
  have inj : Function.Injective L := by
    intro x y he
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,he,sub_self]))
  let f := AddEquiv.ofBijective L (Finite.injective_iff_bijective.mp inj)
  refine ⟨f.trans e,?_,?_⟩
  · change r (e (L u)) = p
    rw [h₁,AddEquiv.apply_symm_apply,hpx]
  · change r (e (L v)) = q
    rw [h₂,AddEquiv.apply_symm_apply,hqy]

end
#print axioms align
end Seven.Tower.PlaneLift
