import SS3.Dip
import SS3.ProductSum

namespace SS3

variable {G : Type*} [AddCommGroup G]

private theorem invariant_sub {H : AddSubgroup G} {f g : G → ℕ}
    (hf : Invariant H f) (hg : Invariant H g) : Invariant H (fun x => f x - g x) :=
  fun x h hh => congrArg₂ Nat.sub (hf x h hh) (hg x h hh)

private theorem layer_pair_le {u v c k : ℕ} (hu : u ≤ c) (hk : k ≤ u) (hv : k + v ≤ c) :
    u + v ≤ c + (u - k) * v := by
  by_cases hz : v = 0
  · simpa only [hz, Nat.add_zero, Nat.mul_zero] using hu
  · have hm : u - k ≤ (u - k) * v := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (u - k) (show 1 ≤ v by omega)
    omega

variable {E : Type*} [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {L P Q : AddSubgroup G} {a b : G}

/-- Two distinct dip subgroups of trivial intersection exceed the available total. -/
theorem Dip.pair_impossible (ha : Dip M W L P a) (hc : Dip M W L Q b)
    (hb : Bad M W) (hl : LeastLow M W L) (hne : P ≠ Q)
    (hi : Nat.card (P ⊓ Q : AddSubgroup G) = 1) : False := by
  let p := Nat.card P
  let q := Nat.card Q
  have hL : Nat.card L = p * q := by
    simpa only [ha.realized.1.sup_eq hc.realized.1 hb hl hne, hi, Nat.mul_one] using
      card_sup_mul_inf P Q
  have hp4 : 4 ≤ p := Nat.le_of_mul_le_mul_right ((hc.index_four hb hl).trans_eq hL) Nat.card_pos
  have hq4 : 4 ≤ q := Nat.le_of_mul_le_mul_right
    ((ha.index_four hb hl).trans_eq (hL.trans (Nat.mul_comm p q))) Nat.card_pos
  let S := sums M W
  let R := profile M W
  let A := layer S R L P
  let B := layer S R L Q
  let V := available S R L
  let f (x : G) := A x - mark (orbit P a) x
  let g (x : G) := B x - mark (orbit Q b) x
  have hpL := ha.realized.1.lt_least hb hl
  have hqL := hc.realized.1.lt_least hb hl
  have hf : Invariant P f :=
    invariant_sub (layer_invariant S R hpL.le) (mark_invariant (le_periods_orbit P a))
  have hg : Invariant Q g :=
    invariant_sub (layer_invariant S R hqL.le) (mark_invariant (le_periods_orbit Q b))
  have hA : total A + 2 * p = p * q := (hl.total_layer hb ha.realized.1.1 hpL).trans hL
  have hB : total B + 2 * q = p * q := (hl.total_layer hb hc.realized.1.1 hqL).trans hL
  have hF : total f + p = total A := by
    simpa only [total_mark, ncard_orbit] using total_sub_add ha.le_layer
  have hG : total g + q = total B := by
    simpa only [total_mark, ncard_orbit] using total_sub_add hc.le_layer
  have hfcount : total f = p * (q - 3) := by
    rw [Nat.mul_sub, Nat.mul_comm p 3]
    omega
  have hgcount : total g = q * (p - 3) := by
    rw [Nat.mul_sub, Nat.mul_comm q p, Nat.mul_comm q 3]
    omega
  have hpoint (x : G) : A x + B x ≤ V x + f x * g x := by
    by_cases hx : x ∈ orbit P a
    · have hy := Set.disjoint_left.mp (ha.disjoint hc hne) hx
      have hm : mark (orbit Q b) x = 0 := by simp only [mark, ite_eq_right hy]
      simpa only [f, g, hm, Nat.sub_zero] using
        layer_pair_le (u := A x) (v := B x) (layer_le S R L P x)
          (ha.le_layer x) (ha.other_add hc.realized hne x)
    · have hm : mark (orbit P a) x = 0 := by simp only [mark, ite_eq_right hx]
      simpa only [f, g, hm, Nat.sub_zero, Nat.add_comm (B x) (A x),
        Nat.mul_comm (B x - mark (orbit Q b) x) (A x)] using
        layer_pair_le (u := B x) (v := A x) (layer_le S R L Q x)
          (hc.le_layer x) (hc.other_add ha.realized hne.symm x)
  have hsum := total_mono hpoint
  rw [total_plus, total_plus] at hsum
  have hV : total V + 3 ≤ p * q := (hl.total_available hb).trans_eq hL
  have hprod := total_product_bound P Q f g hf hg hi (q - 3) (p - 3) hfcount.le hgcount.le
  have hp3 : p - 3 + 3 = p := Nat.sub_add_cancel (by omega)
  have hq3 : q - 3 + 3 = q := Nat.sub_add_cancel (by omega)
  have hmul : (q - 3) * (p - 3) + 3 * p + 3 * q = p * q + 9 := calc
    _ = (q - 3) * (p - 3) + 3 * ((p - 3) + 3) + 3 * ((q - 3) + 3) := by rw [hp3, hq3]
    _ = ((p - 3) + 3) * ((q - 3) + 3) + 9 := by ring
    _ = _ := by rw [hp3, hq3]
  have horders : p + q ≤ 6 := by omega
  omega

end SS3
