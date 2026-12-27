import Tower.UniformDVR
import Tower.UniformFullRay
import Mathlib.NumberTheory.Padics.RingHoms

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField
noncomputable section

attribute [local instance] FirstPair.primeP

variable (p : ℕ) [Fact p.Prime]

def rationalUnitSign : Sq ℚ →* Sign :=
  ((MonoidHom.snd _ _).comp (squareCoordinates (K := ℚ_[p]) PadicInt.irreducible_p
    ((residueSign (ZMod p)).comp (Units.map PadicInt.toZMod.toMonoidHom)))).comp
      (sqMap (Rat.castHom _))

open Classical in
lemma rationalSign_int (n : ℤ) (hn : (n:ZMod p) ≠ 0) :
    rationalUnitSign p (cl (n:ℚ)) = tok (decide (legendreSym p n ≠ 1)) := by
  have nu : IsUnit (n : ℤ_[p]) :=
    Padic.int_isUnit p n (mt (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hn)
  obtain ⟨u,hu⟩ := nu
  have comp : (Rat.castHom ℚ_[p]) (n:ℚ) =
      algebraMap ℤ_[p] ℚ_[p] (u.val*(p:ℤ_[p])^0) := by
    rw [pow_zero,mul_one,hu,map_intCast,map_intCast]
  have h := (congrArg PadicInt.toZMod hu).trans (map_intCast PadicInt.toZMod n)
  change (squareCoordinates _ _ (sqMap (Rat.castHom ℚ_[p]) (cl (n:ℚ)))).2 = _
  rw [sqMap_cl,comp,squareCoordinates_apply]
  change residueSign _ (Units.map PadicInt.toZMod.toMonoidHom u) = _
  rw [residueSign_eq]
  apply congrArg tok
  apply decide_eq_decide.mpr
  change ¬ IsSquare (PadicInt.toZMod u.val) ↔ _
  rw [h]
  exact (not_congr (legendreSym.eq_one_iff p hn)).symm

open Classical in
lemma five_norm_basis {c : Bool} (h : p % modulus = SignAction.seed c % modulus) :
    ∀ t ∈ normBasis, rationalUnitSign p (cl t) =
      rationalUnitSign 797 (cl t) := by
  have pf : p.Prime := Fact.out
  have big : 71 < p := by
    have hp : p > 0 := pf.pos
    have he : SignAction.seed c % modulus = SignAction.seed c := by cases c <;> decide
    rw [he] at h
    have := Nat.mod_le p modulus
    cases c <;> simp [SignAction.seed] at h <;> omega
  have hn (n : ℕ) (pos : 0 < n) (lt : n ≤ 71) : ((n:ℤ):ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,Ne,CharP.cast_eq_zero_iff (ZMod p)]
    exact Nat.not_dvd_of_pos_of_lt pos (by omega)
  have facts := five_symbols h
  have seedFacts := five_symbols (p := 797) (c := false) rfl
  have same (n : ℤ) (a : (n:ZMod p) ≠ 0) (b : (n:ZMod 797) ≠ 0)
      (e : legendreSym p n = legendreSym 797 n) :
      rationalUnitSign p (cl (n:ℚ)) = rationalUnitSign 797 (cl (n:ℚ)) := by
    rw [rationalSign_int p n a,rationalSign_int 797 n b,e]
  intro t ht
  simp [normBasis] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · have nz : ((-1:ℤ):ZMod p) ≠ 0 := by simp
    simpa only [Int.cast_neg,Int.cast_one] using same (-1) nz (by decide +kernel) (facts.1.trans seedFacts.1.symm)
  · simpa only [Int.cast_ofNat] using
      same 2 (hn 2 (by decide) (by decide)) (by decide +kernel) (facts.2.1.trans seedFacts.2.1.symm)
  · simpa only [Int.cast_ofNat] using
      same 3 (hn 3 (by decide) (by decide)) (by decide +kernel) (facts.2.2.1.trans seedFacts.2.2.1.symm)
  · simpa only [Int.cast_ofNat] using
      same 11 (hn 11 (by decide) (by decide)) (by decide +kernel) (facts.2.2.2.1.trans seedFacts.2.2.2.1.symm)
  · simpa only [Int.cast_ofNat] using
      same 71 (hn 71 (by decide) (by decide)) (by decide +kernel) (facts.2.2.2.2.trans seedFacts.2.2.2.2.symm)

theorem common_norm {B : Built} (F : FullPrimeFamily B) {a : Side} {ps : List ℕ}
    (hs : Valid ps) (sub : ∀ q ∈ ps, q ∈ fixedPrimes)
    (hp : F.family.D.good p) (y : Old a ps) :
    rationalUnitSign p (normMap a y.val) = rationalUnitSign 797 (normMap a y.val) :=
  old_norm_agreement hs sub _ _ (five_norm_basis p (F.residues p hp)) y

#print axioms common_norm
end
end Seven.Tower.Uniform
