import Descent.GlobalImage

namespace Seven.Descent.Global

open NumberField
noncomputable section

set_option maxHeartbeats 900000
namespace Dya

abbrev V := ℤ × ℤ × ℤ × ℤ
variable {a : Side}

def val (a : Side) (x : V) := elem a x.1 x.2.1 x.2.2.1 x.2.2.2
def digit (n : ℕ) : V := (n%2,n/2%2,n/4%2,n/8%2)
def vector (n : ℕ) : V := (n%4,n/4%4,n/16%4,n/64%4)

theorem sub (a : Side) (x y : V) : val a (x-y) = val a x - val a y := by
  rcases x with ⟨i,j,k,l⟩
  rcases y with ⟨u,v,w,t⟩
  simp [val,elem,FirstPair.coord]; ring

def half (x : V) : V := (x.1/2,x.2.1/2,x.2.2.1/2,x.2.2.2/2)
def lo (x : V) := x.1%2 + 2*(x.2.1%2) + 4*(x.2.2.1%2) + 8*(x.2.2.2%2)

theorem split (a : Side) (x : V) :
    val a x = val a (digit (lo x).toNat) + 2 * val a (half x) := by
  have he : digit (lo x).toNat =
      (x.1%2,x.2.1%2,x.2.2.1%2,x.2.2.2%2) := by
    simp [digit,lo,Prod.ext_iff]; omega
  rw [he]
  have hh (i : ℤ) : (i : O a) = (↑(i%2) : O a) + 2*(↑(i/2) : O a) := by
    exact_mod_cast (show i = i%2 + 2*(i/2) by omega)
  simp only [val,elem,FirstPair.coord,half]
  linear_combination hh x.1 + s a * hh x.2.1 + z a * hh x.2.2.1 + s a * z a * hh x.2.2.2

theorem two_check (a : Side) :
    (List.range 16).all (fun n => decide (n = 0 ∨
      ¬(16 : ℤ) ∣ (((val a (digit n) : K a)).norm.norm).num)) = true := by
  cases a <;> decide +kernel

theorem no_carry {x : V} (h : (2 : O a) ∣ val a x) :
    x.1%2 = 0 ∧ x.2.1%2 = 0 ∧ x.2.2.1%2 = 0 ∧ x.2.2.2%2 = 0 := by
  let n := (lo x).toNat
  have hn : n < 16 := by unfold n lo; omega
  have ht := of_decide_eq_true (List.all_eq_true.mp (two_check a) n (List.mem_range.mpr hn))
  have hd : (2 : O a) ∣ val a (digit n) := by
    rw [split] at h
    exact (dvd_add_left (dvd_mul_right _ _)).mp h
  obtain ⟨y,hy⟩ := hd
  have h2 : Algebra.norm ℤ (2 : O a) = 16 := by
    apply Int.cast_injective (α := ℚ)
    rw [norm]
    cases a <;> decide +kernel
  have hz : n = 0 := ht.resolve_right (by
    rw [← norm,Rat.num_intCast,hy,map_mul,h2]
    exact fun hbad => hbad (dvd_mul_right _ _))
  unfold n lo at hz
  omega

theorem cancel_two {x : V} {m : O a} (h : 2*m ∣ val a x) :
    m ∣ val a (half x) := by
  obtain ⟨hi,hj,hk,hl⟩ := no_carry (dvd_trans (dvd_mul_right _ _) h)
  have hz : lo x = 0 := by simp [lo,hi,hj,hk,hl]
  have he : val a (digit 0) = 0 := by norm_num [val,digit,elem,FirstPair.coord]
  rw [split,hz,Int.toNat_zero,he,zero_add] at h
  exact (mul_dvd_mul_iff_left (by norm_num : (2 : O a) ≠ 0)).mp h

theorem four {x : V} (h : (4 : O a) ∣ val a x) :
    x.1%4 = 0 ∧ x.2.1%4 = 0 ∧ x.2.2.1%4 = 0 ∧ x.2.2.2%4 = 0 := by
  rw [show (4 : O a) = 2*2 by norm_num] at h
  have hl := no_carry (dvd_trans (dvd_mul_right _ _) h)
  have hh := no_carry (cancel_two h)
  simp only [half] at hh
  omega

def code (x : V) := x.1%8 + 8*(x.2.1%8) + 64*(x.2.2.1%8) + 512*(x.2.2.2%8)

theorem eight {x y : V} (h : (8 : O a) ∣ val a x - val a y) : code x = code y := by
  rw [← sub,show (8 : O a) = 2*4 by norm_num] at h
  have hl := no_carry (dvd_trans (dvd_mul_right _ _) h)
  have hh := four (cancel_two h)
  simp only [half,Prod.fst_sub,Prod.snd_sub] at hl hh
  unfold code
  rw [show x.1%8 = y.1%8 by omega,show x.2.1%8 = y.2.1%8 by omega,
      show x.2.2.1%8 = y.2.2.1%8 by omega,show x.2.2.2%8 = y.2.2.2%8 by omega]

theorem mod_four (u : O a) : ∃ i : Fin 256, ∃ y : O a, u = val a (vector i) + 4*y := by
  let I := ideal (4 : O a)
  have hcard : Nat.card (O a ⧸ I) = 256 := by
    rw [cardinal]
    have h4 : Algebra.norm ℤ (4 : O a) = 256 := by
      apply Int.cast_injective (α := ℚ)
      rw [norm]
      cases a <;> decide +kernel
    rw [h4]; rfl
  let _ : Finite (O a ⧸ I) := (Nat.card_pos_iff.mp (by rw [hcard]; decide : 0 < Nat.card (O a ⧸ I))).2
  let f (i : Fin 256) : O a ⧸ I := Ideal.Quotient.mk I (val a (vector i))
  have hi : Function.Injective f := by
    intro i j hij
    have hd : (4 : O a) ∣ val a (vector i - vector j) := by
      rw [sub,← Ideal.mem_span_singleton]
      exact Ideal.Quotient.eq.mp hij
    have hh := four hd
    simp [vector] at hh
    apply Fin.ext
    omega
  obtain ⟨i,h⟩ := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [Nat.card_fin,hcard]⟩).2 (Ideal.Quotient.mk I u)
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h.symm)
  exact ⟨i,y,(sub_eq_iff_eq_add'.mp hy)⟩

theorem of_eight {x y : V} (h : code x = code y) : (8 : O a) ∣ val a x - val a y := by
  have he : x.1%8 = y.1%8 ∧ x.2.1%8 = y.2.1%8 ∧ x.2.2.1%8 = y.2.2.1%8 ∧
      x.2.2.2%8 = y.2.2.2%8 := by unfold code at h; omega
  have hd (i j : ℤ) (hj : i%8 = j%8) : (i : O a) - j = 8*(↑((i-j)/8) : O a) := by
    exact_mod_cast (show i-j = 8*((i-j)/8) by omega)
  refine ⟨elem a ((x.1-y.1)/8) ((x.2.1-y.2.1)/8) ((x.2.2.1-y.2.2.1)/8)
    ((x.2.2.2-y.2.2.2)/8),?_⟩
  simp only [val,elem,FirstPair.coord]
  linear_combination hd _ _ he.1 + s a * hd _ _ he.2.1 + z a * hd _ _ he.2.2.1 +
    s a * z a * hd _ _ he.2.2.2

#print axioms mod_four
end Dya

end
end Seven.Descent.Global
