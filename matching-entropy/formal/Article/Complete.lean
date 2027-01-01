import Article.Charges

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

def Simple (G : Net V E) :=
  ∀ e∈G.live,∀ i∈G.live,G.ends G.verts e=G.ends G.verts i → e=i

abbrev Edge (n : ℕ) := Finset (Fin n)
def full (n : ℕ) : Net (Fin n) (Edge n) where
  verts := univ
  star v := univ.filter fun e => e.card=2 ∧ v∈e
  even := by
    intro e
    by_cases t : e.card=2 <;> simp [t]

variable {n : ℕ}

@[simp] theorem full_verts : (full n).verts=univ := rfl

@[simp] theorem full_star {i : Fin n} {e : Edge n} :
    e∈(full n).star i ↔ e.card=2 ∧ i∈e := by simp [full]

@[simp] theorem full_live {e : Edge n} : e∈(full n).live ↔ e.card=2 := by
  simp only [live_iff,full_verts,mem_univ,true_and,full_star]
  constructor
  · rintro ⟨_,a,_⟩;exact a
  intro a
  obtain ⟨i,m⟩ := card_pos.mp (show 0<e.card by omega)
  exact ⟨i,a,m⟩

theorem full_simple (n : ℕ) : (full n).Simple := by
  intro e a i b m
  rw [full_live] at a b
  simpa [ends,full,a,b] using m

omit [Fintype E] in
theorem to_full (ncard : G.verts.card=n) {v} (hv : v∈G.verts) (w : Fin n) :
    ∃ π f,G.Map (full n) π f ∧ f v=w := by
  let k : G.verts ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using ncard)
  let g := k.trans (Equiv.swap (k ⟨v,hv⟩) w)
  let f := fun u => if a : u∈G.verts then g ⟨u,a⟩ else w
  let π (e) := (G.ends G.verts e).image f
  have a : Set.InjOn f ↑G.verts := by
    intro i hi j hj e
    have p : i∈G.verts := hi
    have q : j∈G.verts := hj
    simp only [f,p,q,↓reduceDIte] at e
    exact congrArg Subtype.val (g.injective e)
  refine ⟨π,f,⟨by simp,?_,?_⟩,by simp [f,g,hv]⟩
  · intro i _
    obtain ⟨j,rfl⟩ := g.surjective i
    exact ⟨j.val,j.property,by simp [f]⟩
  intro i hi e he
  have r : G.ends G.verts e⊆G.verts := filter_subset _ _
  have t : (π e).card=2 :=
    (card_image_iff.mpr (a.mono r)).trans ((G.active e).trans (ite_eq_left he))
  rw [full_star,and_iff_right t]
  constructor
  · intro b
    obtain ⟨j,m,h⟩ := mem_image.mp b
    rw [←a (r m) hi h]; exact (mem_filter.mp m).2
  exact fun b => mem_image_of_mem _ (mem_filter.mpr ⟨hi,b⟩)

theorem reduce (ncard : G.verts.card=n) {v} (hv : v∈G.verts) (w : Fin n)
    {c : ℝ} (p : 0≤c) (b : ∀ y∈hull (full n).states,(full n).D y ≤ c*(full n).W w y)
    (h : x∈hull G.states) : G.D x ≤ c*G.W v x := by
  obtain ⟨π,f,k,e⟩ := to_full ncard hv w
  exact k.apply_bound h hv p (e.symm ▸ b)

end Net
end
end MatchingEntropy
