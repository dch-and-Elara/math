import Descent.GlobalImage

namespace Seven.Descent.Global

open NumberField Seven.Mumford
noncomputable section

set_option maxHeartbeats 600000
variable {a : Side} {p : ℕ}

def integral (x : K a) : O a := elem a x.re.re.num x.re.im.num x.im.re.num x.im.im.num

def piOf (a : Side) (f : OddFactor) := integral (QPoly.eval (root a) f.uniformizer)

def nonzeroTest (p : ℕ) (g x : O a) : Bool :=
  [0,1,2].any fun n : ℕ =>
    decide (¬ (p : ℤ) ∣ (((↑(x+n*g) : K a)).norm.norm).num)

theorem test_nonzero {g x : O a} (hn : p ∣ Ideal.absNorm (ideal g))
    (h : nonzeroTest p g x = true) : x ∉ ideal g := by
  intro hx
  obtain ⟨n,_,ht⟩ := List.any_eq_true.mp h
  have hd : g ∣ x + n*g := dvd_add (Ideal.mem_span_singleton.mp hx) (dvd_mul_left _ _)
  have hh := hn.trans (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem (ideal g)).mpr (Ideal.mem_span_singleton.mpr hd)))
  rw [Ideal.absNorm_span_singleton] at hh
  apply of_decide_eq_true ht
  rw [← norm,Rat.num_intCast]
  exact_mod_cast (Int.natCast_dvd_natCast.mpr hh : (p : ℤ) ∣ ((Algebra.norm ℤ (x+n*g)).natAbs : ℤ))
    |>.trans (by simp)

theorem eval_map {R T : Type*} [CommRing R] [CommRing T] (h : R →+* T) (x : R) (u : IPoly) :
    h (IPoly.eval x u) = IPoly.eval (h x) u := by
  induction u with
  | nil => exact map_zero _
  | cons t ts ih => simp [IPoly.eval,ih]

def oddFactorTest (a : Side) (p : ℕ) (f : OddFactor) : Bool :=
  let g := piOf a f
  let x := IPoly.eval (z a) f.factor
  let t := integral (QPoly.eval (root a) f.overFactor)
  decide ((g : K a) = QPoly.eval (root a) f.uniformizer ∧
    (g : K a) ∈ (above a p).map (fun v : O a => (v : K a)) ∧
    ((g : K a).norm.norm = ((p^f.degree : ℕ) : ℚ) ∨
      (g : K a).norm.norm = -((p^f.degree : ℕ) : ℚ)) ∧
    (x : K a) = ((g*t : O a) : K a) ∧ 0 < f.degree ∧
    eulerBit p f.degree f.factor f.nonsquare = some 1) &&
    nonzeroTest p g (IPoly.eval (z a) f.nonsquare)

structure OddField (a : Side) (p : ℕ) (f : OddFactor) : Prop where
  above_mem : piOf a f ∈ above a p
  gen : (piOf a f : K a) = QPoly.eval (root a) f.uniformizer
  two : (2 : O a) ∉ ideal (piOf a f)
  norm_dvd : p ∣ Ideal.absNorm (ideal (piOf a f))
  root : IPoly.eval (z a) f.factor ∈ ideal (piOf a f)
  nonsq : ¬SquareAt (ideal (piOf a f)) (IPoly.eval (z a) f.nonsquare)
  nunit : IPoly.eval (z a) f.nonsquare ∉ ideal (piOf a f)

theorem oddFactor_sound {f : OddFactor} (hp : p ∈ support) (h2 : 2 < p)
    (h : oddFactorTest a p f = true) : OddField a p f := by
  obtain ⟨h,hu⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hgen,hm,hn,he,hdeg,hbit⟩ := of_decide_eq_true h
  obtain ⟨u,hm,heu⟩ := List.mem_map.mp hm
  have hmem : piOf a f ∈ above a p := (RingOfIntegers.ext heu : u = piOf a f) ▸ hm
  let g := piOf a f
  let I := ideal g
  let _ : I.IsMaximal := maximal ((packets a hp).all _ hmem).1
  have hcard : Ideal.absNorm I = p^f.degree := by
    rw [show I = ideal (piOf a f) from rfl,ideal,Ideal.absNorm_span_singleton]
    rw [← norm] at hn
    rcases hn with hn | hn
    · have e : Algebra.norm ℤ (piOf a f) = (p^f.degree : ℕ) := by exact_mod_cast hn
      simp [e]
    · have e : Algebra.norm ℤ (piOf a f) = -((p^f.degree : ℕ) : ℤ) := by exact_mod_cast hn
      simp [e]
  have hd : p ∣ Ideal.absNorm I := hcard.symm ▸ dvd_pow_self _ hdeg.ne'
  have hr : IPoly.eval (z a) f.factor ∈ I :=
    Ideal.mem_span_singleton.mpr ⟨_,RingOfIntegers.ext he⟩
  have hnu := test_nonzero hd hu
  let R := O a ⧸ I
  let q := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  have hz : (p : R) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ((packets a hp).all _ hmem).2)
  let _ : CharP R p := (CharP.charP_iff_prime_eq_zero (rational_prime hp)).mpr hz
  have hchar : ringChar R ≠ 2 := by rw [ringChar.eq R p]; omega
  have ht : (2 : O a) ∉ I := by
    intro h
    have hzero : (2 : R) = 0 := by simpa [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have := (CharP.cast_eq_zero_iff R p 2).mp (by simpa using hzero)
    exact (not_le_of_gt h2) (Nat.le_of_dvd (by decide) this)
  refine ⟨hmem,hgen,ht,hd,hr,?_,hnu⟩
  let _ : Infinite (O a) := Infinite.of_injective (fun n : ℕ => (n : O a)) Nat.cast_injective
  rw [Ideal.absNorm_eq_natCard] at hcard
  let _ : Finite R := (Nat.card_pos_iff.mp (show 0 < Nat.card R by
    rw [show Nat.card R = _ from hcard]; exact pow_pos (by omega) _)).2
  let _ := Fintype.ofFinite R
  have hq : Fintype.card R = p^f.degree := by rwa [← Nat.card_eq_fintype_card]
  have hv : IPoly.eval (q (z a)) f.factor = 0 := by
    rw [← eval_map]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have hv' : IPoly.eval (q (z a)) f.nonsquare ≠ 0 := by
    rw [← eval_map]; exact mt Ideal.Quotient.eq_zero_iff_mem.mp hnu
  intro hs
  have hsq : IsSquare (IPoly.eval (q (z a)) f.nonsquare) := by rw [← eval_map]; exact hs
  exact Nat.one_ne_zero ((eulerBit_sound hz hchar hq hv hv' hbit).2.mp hsq)

end
end Seven.Descent.Global
