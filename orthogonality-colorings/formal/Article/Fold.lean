import Article.Equality

/-! The Fourier transform is taken on all sign vectors. Multiplication
by the parity character exchanges each frequency with its complement. -/
namespace OrthoColor
open Finset
open scoped Matrix symmDiff
noncomputable section
set_option maxHeartbeats 800000
variable {n d : ℕ}

def masked (f : Vertex n → Op d) (x : Vertex n) := f x + χ univ x • f x

theorem diff_univ (s : Vertex n) : s ∆ univ = sᶜ := by ext;simp [mem_symmDiff]

theorem cf_masked (f : Vertex n → Op d) (s : Vertex n) :
    cf (masked f) s = cf f s + cf f sᶜ := by
  unfold masked
  rw [cf_add,cf_χ,diff_univ]

theorem parity_ext {f g : Vertex n → Op d}
    (h : ∀ s, cf f s + cf f sᶜ = cf g s + cf g sᶜ)
    (x : Vertex n) (hx : χ univ x = 1) : f x = g x := by
  have e : cf (masked f) = cf (masked g) := funext fun s => by rw [cf_masked,cf_masked,h]
  have he : masked f x = masked g x := by
    rw [←inversion (masked f) x,←inversion (masked g) x,e]
  simp only [masked,hx,one_smul] at he
  have hh := congrArg (fun A : Op d => (1/2:ℝ) • A) he
  exact (show f x = (1/2:ℝ) • (f x + f x) by module).trans
    (hh.trans (show (1/2:ℝ) • (g x + g x) = g x by module))

theorem parity_zero {f : Vertex n → Op d} (h : ∀ x, χ univ x = 1 → f x = 0) (s : Vertex n) :
    cf f s + cf f sᶜ = 0 := by
  have e : masked f = fun _ => 0 := by
    funext x
    have u : χ univ x = 1 ∨ χ univ x = -1 :=
      sq_eq_one_iff.mp (by rw [pow_two,χ_sq])
    rcases u with u|u
    · simp [masked,h x u]
    simp [masked,u]
  rw [←cf_masked,e,cf_zero]

structure Quadratic (a : Vertex n → Op d) : Prop where
  at_zero : a ∅ = 1
  sparse : ∀ s, s ≠ ∅ → s.card ≠ 2 → a s = 0
  herm : ∀ s, (a s)ᴴ = a s

def folded (f : Vertex n → Op d) (s : Vertex n) : Op d :=
  if s.card ≤ 2 then (n:ℝ) • (cf f s + cf f sᶜ) else 0

namespace Coloring
variable (C : Coloring n d n) (a : Fin n) (dn : 4 ∣ n) (hn : 12 ≤ n)
include dn hn

theorem vanish_high (s : Vertex n) (h : 2 < s.card) (g : 2 < sᶜ.card) :
    cf (C.P a) s = 0 := by
  exact (C.equality dn (by omega) a).2 s (by rintro rfl;simp at h) h.ne' g.ne'

theorem quadratic : Quadratic (folded (C.P a)) where
  at_zero := by
    have e : cf (C.P a) (∅:Vertex n)ᶜ = 0 := by
      apply (C.equality dn (by omega) a).2
      · intro h
        have he := congrArg Finset.card h
        simp at he
        omega
      · simp;omega
      simp
    rw [folded,ite_eq_left (by simp),e,add_zero]
    exact (C.equality dn (by omega) a).1
  sparse s ns h := by
    unfold folded
    split
    next hs =>
      have big : 2 < sᶜ.card := by rw [card_compl,Fintype.card_fin];omega
      have e := (C.equality dn (by omega) a).2 s ns h big.ne'
      have g := (C.equality dn (by omega) a).2 sᶜ
        (by intro e;rw [e,card_empty] at big;omega) big.ne' (by rwa [compl_compl])
      rw [e,g,add_zero,smul_zero]
    rfl
  herm s := by unfold folded;split <;> simp [C.herm_cf]

theorem expansion (x : Vertex n) (hx : χ univ x = 1) :
    series (folded (C.P a)) x = (n:ℝ) • C.P a x := by
  apply parity_ext (g:=fun y => (n:ℝ) • C.P a y) _ x hx
  intro s
  rw [cf_series,cf_series,cf_smul,cf_smul,folded,folded,compl_compl]
  have he : sᶜ.card = n - s.card := by rw [card_compl,Fintype.card_fin]
  have hs : s.card ≤ n := by simpa using card_le_univ s
  split_ifs with lo hi hi
  · omega
  · rw [add_zero,smul_add]
  · rw [zero_add,add_comm (cf _ sᶜ),smul_add]
  · rw [C.vanish_high a dn hn s (by omega) (by omega),
      C.vanish_high a dn hn sᶜ (by omega) (by rw [compl_compl];omega)]
    simp

end Coloring
end
end OrthoColor
