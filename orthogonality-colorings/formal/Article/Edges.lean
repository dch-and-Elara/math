import Article.Fold

namespace OrthoColor
open Finset
open scoped Matrix symmDiff
noncomputable section
set_option maxHeartbeats 700000
variable {n d : ℕ}

theorem diff_twice (s t : Vertex n) : s ∆ t ∆ t = s := symmDiff_symmDiff_cancel_right _ _

theorem square_diff (s : Vertex n) : s ∆ s = (∅:Vertex n) := by ext;simp

theorem diff_card (s t : Vertex n) : s.card ≤ (s ∆ t).card + t.card := by
  have sub : s ⊆ (s ∆ t) ∪ t := by
    intro i hi
    by_cases h : i ∈ t <;> simp [h,hi]
  exact (card_le_card sub).trans (card_union_le _ _)

def coeff (A : Vertex n → Op d) (s t : Vertex n) := A (s ∆ t) * A t
def edgePoly (A : Vertex n → Op d) (z x : Vertex n) := series A x * series A (x ∆ z)

theorem edge_coeff (A : Vertex n → Op d) (z s : Vertex n) :
    cf (edgePoly A z) s = ∑ t, χ t z • coeff A s t := by
  have h := cf_mul (series A) A s z
  simp only [cf_series] at h
  exact h

theorem Quadratic.high {A : Vertex n → Op d} (H : Quadratic A) (s : Vertex n)
    (hs : 4 < s.card) (t : Vertex n) : coeff A s t = 0 := by
  have van (r : Vertex n) (h : 2 < r.card) : A r = 0 :=
    H.sparse r (by rintro rfl;simp at h) h.ne'
  unfold coeff
  by_cases ht : 2 < t.card
  · rw [van t ht,mul_zero]
  rw [van (s ∆ t) (by have := diff_card s t;omega),zero_mul]

theorem small_ext (hn : 8 < n) {f : Vertex n → Op d}
    (h : ∀ x, χ univ x = 1 → f x = 0) (big : ∀ s, 4 < s.card → cf f s = 0)
    (s : Vertex n) : cf f s = 0 := by
  by_cases e : 4 < s.card
  · exact big s e
  have t := parity_zero h s
  rw [big sᶜ (by rw [card_compl,Fintype.card_fin];omega),add_zero] at t
  exact t

/-- The normalized pair coefficients are the coefficients of n times
one color. The constant coefficient is therefore the identity. -/
structure Solution (n d : ℕ) where
  A : Vertex n → Op d
  q : Quadratic A
  eqn : ∀ s : Vertex n, ∀ z ∈ bal n, ∑ t, χ t z • coeff A s t = 0

def Coloring.solution (C : Coloring n d n) (dn : 4 ∣ n) (hn : 12 ≤ n)
    (a : Fin n) : Solution n d where
  A := folded (C.P a)
  q := C.quadratic a dn hn
  eqn s z hz := by
    let A := folded (C.P a)
    rw [←edge_coeff]
    apply small_ext (by omega)
    · intro x hx
      have hy : χ univ (x ∆ z) = 1 := by rw [χ_diff,hx,χ_bal dn hz,one_mul]
      rw [edgePoly,C.expansion a dn hn _ hx,C.expansion a dn hn _ hy,smul_mul_assoc,
        mul_smul_comm,C.edge a x _ (adjacent (dvd_trans (by decide : 2 ∣ 4) dn) hz x),
        smul_zero,smul_zero]
    · intro t ht
      rw [edge_coeff]
      exact sum_eq_zero (fun u _ => by rw [(C.quadratic a dn hn).high t ht u,smul_zero])

theorem Solution.full_edge (S : Solution n d) {z : Vertex n} (hz : z ∈ bal n)
    (x : Vertex n) : series S.A x * series S.A (x ∆ z) = 0 := by
  change edgePoly S.A z x = 0
  rw [←inversion (edgePoly S.A z) x]
  exact sum_eq_zero fun s _ => by rw [edge_coeff,S.eqn _ _ hz,smul_zero]

end
end OrthoColor
