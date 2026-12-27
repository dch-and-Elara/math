import Tower.NormFuture
import Descent.GlobalOddDecode

namespace Seven.Tower.Norm
open Seven.Descent Seven.Descent.Global NumberField
noncomputable section

theorem quartic_residue_square {p : ℕ} [Fact p.Prime] (odd : Odd p)
    {F : Type} [Field F] (ι : ZMod p →+* F) (hc : Nat.card F = p^4) (x : ZMod p) :
    IsSquare (ι x) := by
  have hp : p.Prime := Fact.out
  have : Finite F := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ hp.ne_zero))
  let _ := Fintype.ofFinite F
  by_cases hx : x = 0
  · rw [hx,map_zero]; exact IsSquare.zero
  by_cases h : ringChar F = 2
  · exact FiniteField.isSquare_of_char_two h _
  rw [FiniteField.isSquare_iff h ((map_ne_zero_iff ι ι.injective).mpr hx),
    ← Nat.card_eq_fintype_card,hc,← map_pow]
  obtain ⟨t,ht⟩ := odd
  have he : p^4/2 = (p-1)*(4*t^3+8*t^2+6*t+2) := by
    rw [ht,Nat.add_sub_cancel,show (2*t+1)^4 = 2*((2*t)*(4*t^3+8*t^2+6*t+2))+1 by ring]
    omega
  rw [he,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow,map_one]

/-- A rational integer unit becomes a square in the local quartic
factor whose residue degree is four. The factor data come from the
checked odd certificate and the lift from Hensel's lemma. -/
theorem quartic_unit_class {a : Side} {p : ℕ} {f : OddFactor} (hp : p ∈ support)
    (odd : 2 < p) (hf : f.degree = 4) (checked : oddFactorTest a p f = true)
    (v : Global.Place a) (place : v.g = piOf a f) (t : ℤ) (unit : ¬ (p : ℤ) ∣ t) :
    cl (v.embed (t : Global.K a)) = 1 := by
  have prm := rational_prime hp
  let _ : Fact p.Prime := ⟨prm⟩
  have H := oddFactor_sound hp odd checked
  let I := ideal v.g
  let _ : I.IsMaximal := maximal v.prime
  let R := O a ⧸ I
  let _ := Ideal.Quotient.field I
  let q := Ideal.Quotient.mk I
  have hz : (p : R) = 0 := by
    rw [← map_natCast q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr (place ▸ ((packets a hp).all _ H.above_mem).2)
  let _ : CharP R p := (CharP.charP_iff_prime_eq_zero prm).mpr hz
  let ι := ZMod.castHom (dvd_refl p) R
  have hcast : ι (t : ZMod p) = q (t : O a) := by rw [map_intCast,map_intCast]
  have hunit : (t : O a) ∉ I := by
    intro he
    have hq : q (t : O a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [← hcast,← map_zero ι,ι.injective.eq_iff,ZMod.intCast_zmod_eq_zero_iff_dvd] at hq
    exact unit hq
  have hc : Nat.card R = p^4 := by
    have := (of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1).2.2.1
    let _ : Infinite (O a) := Infinite.of_injective (fun n : ℕ => (n : O a)) Nat.cast_injective
    rw [← Ideal.absNorm_eq_natCard,show I = ideal (piOf a f) by rw [← place],ideal,
      Ideal.absNorm_span_singleton]
    rw [← Global.norm,hf] at this
    rcases this with h | h
    · exact_mod_cast congrArg Int.natAbs (show Algebra.norm ℤ (piOf a f) = (p^4 : ℕ) by exact_mod_cast h)
    · simpa using congrArg Int.natAbs
        (show Algebra.norm ℤ (piOf a f) = -((p^4 : ℕ) : ℤ) by exact_mod_cast h)
  have htwo : (2 : O a) ∉ ideal v.g := by rw [place]; exact H.two
  have hs : SquareAt I (t : O a) := by
    change IsSquare (q (t : O a))
    rw [← hcast]
    exact quartic_residue_square (prm.odd_of_ne_two (by omega)) ι hc _
  have hcastK : ((t : O a) : Global.K a) = (t : Global.K a) :=
    map_intCast (algebraMap (O a) (Global.K a)) t
  rw [← hcastK,cl_eq,v.square_int]
  exact (local_square_iff htwo hunit).mpr hs

theorem unit_at85121 (t : ℤ) (unit : ¬ (85121 : ℤ) ∣ t) :
    localize .J 85121 (cl (t : Global.K .J)) = 1 := by
  let fs := OddArchive.Jp85121.factors
  have h : factorsOK .J 85121 fs = true := by decide +kernel
  let d := oddFrameOf h
  funext v
  let f := fs[d.slots v]
  have hc : (fs.all (oddFactorTest .J 85121)) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have hm : f ∈ fs := List.getElem_mem _
  have hall : fs.all (fun f => decide (f.degree = 4)) = true := by decide +kernel
  have ht : f.degree = 4 := of_decide_eq_true (List.all_eq_true.mp hall f hm)
  change sqMap v.val.embed (cl (t : Global.K .J)) = 1
  rw [sqMap_cl]
  exact quartic_unit_class d.good (by decide) ht
    (List.all_eq_true.mp hc f hm) v.val (d.match_g v) t unit

end
#print axioms quartic_unit_class
#print axioms unit_at85121
end Seven.Tower.Norm
