import Characters.Table
import Mathlib.Tactic.Abel

namespace Seven.Tower.OrbitGluing
open Seven.Characters
noncomputable section
variable {G M : Type} [Group G] [AddCommGroup M] {n : ℕ}
  (π : G → Cube n) (mul : ∀ g h, π (g*h) = π g + π h)

include mul in
lemma representatives :
    ∃ r : Cube n → G, ∀ i g, i + π g + π (r (i + π g)) = i + π (r i) := by
  classical
  let orbit (i : Cube n) : Set (Cube n) := Set.range fun g => i + π g
  have ne (i : Cube n) : (orbit i).Nonempty := ⟨_,1,rfl⟩
  have he (i : Cube n) (g : G) : orbit (i + π g) = orbit i := by
    ext j
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨g*h,by simp only [mul,add_assoc]⟩
    rintro ⟨h,rfl⟩
    refine ⟨g⁻¹*h,?_⟩
    change i + π g + π (g⁻¹*h) = i + π h
    rw [add_assoc,← mul,mul_inv_cancel_left]
  let pick (s : Set (Cube n)) := if h : s.Nonempty then h.choose else 0
  have hp (i : Cube n) : pick (orbit i) ∈ orbit i := by
    rw [show pick (orbit i) = (ne i).choose by simp [pick, ne]]
    exact (ne i).choose_spec
  choose r hr using (show ∀ i, ∃ g, i + π g = pick (orbit i) from hp)
  exact ⟨r,fun i g => by rw [hr,hr,he]⟩

omit [AddCommGroup M] in
include mul in
theorem transport (t : G → Cube n → M → M)
    (law : ∀ g h i x, t (g*h) i x = t g i (t h (i + π g) x))
    (localFixed : ∀ i, ∃ x, ∀ g, π g = 0 → t g i x = x) :
    ∃ x : Cube n → M, ∀ g i, t g i (x (i+π g)) = x i := by
  choose b hb using localFixed
  obtain ⟨r,hr⟩ := representatives π mul
  refine ⟨fun i => t (r i) i (b (i+π (r i))),fun g i => ?_⟩
  let h := (r i)⁻¹ * (g*r (i+π g))
  have e : r i * h = g * r (i+π g) := mul_inv_cancel_left _ _
  have hz : π h = 0 := by
    have he := hr i g
    rw [add_assoc,← mul,← e,mul,← add_assoc] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  rw [← law,← e,hr,law,hb _ _ hz]

include mul in
theorem glue (act : G → M →+ M) (law : ∀ g h x, act (g*h) x = act g (act h x))
    (z : G → Cube n → M)
    (crossed : ∀ g h i, z (g*h) i = z g i + act g (z h (i+π g)))
    (localZero : ∀ i, ∃ x, ∀ g, π g = 0 → z g i = act g x - x) :
    ∃ x : Cube n → M, ∀ g i, z g i = act g (x (i+π g)) - x i := by
  let t := fun g i x => act g x - z g i
  have ht (g h : G) (i : Cube n) (x : M) : t (g*h) i x = t g i (t h (i+π g) x) := by
    unfold t
    rw [law,crossed,map_sub]
    abel
  have hfix (i : Cube n) : ∃ x, ∀ g, π g = 0 → t g i x = x := by
    obtain ⟨x,hx⟩ := localZero i
    exact ⟨x,fun g h => by unfold t; rw [hx g h,sub_sub_cancel]⟩
  obtain ⟨x,hx⟩ := transport π mul t ht hfix
  exact ⟨x,fun g i => eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp (hx g i)).symm)⟩

end
#print axioms glue
end Seven.Tower.OrbitGluing
