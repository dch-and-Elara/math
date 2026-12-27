import Tower.UniformOldImage
import Tower.UniformCompletion

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global NumberField
noncomputable section

abbrev latePrime : ℕ := 85121
local instance latePrime_prime : Fact latePrime.Prime := ⟨by norm_num⟩

lemma late_above (a : Side) : above a latePrime = [(latePrime:O a)] := by
  cases a with
  | J =>
    change [elem .J 85121 0 0 0] = [(85121:O .J)]
    congr 1
    apply RingOfIntegers.ext
    decide +kernel
  | B =>
    change [elem .B 85121 0 0 0] = [(85121:O .B)]
    congr 1
    apply RingOfIntegers.ext
    decide +kernel

lemma late_isPrime (a : Side) : Prime (latePrime:O a) := by
  exact ((packets a (show latePrime ∈ support by decide)).all _ (by rw [late_above]; simp)).1

def latePlace (a : Side) : Place a := ⟨latePrime,late_isPrime a⟩

def lateAbove (a : Side) : Above a latePrime :=
  ⟨latePlace a,by rw [late_above]; simp [latePlace]⟩

instance lateAbove_unique (a : Side) : Unique (Above a latePrime) where
  default := lateAbove a
  uniq := by
    rintro ⟨⟨g,hg⟩,hx⟩
    apply Subtype.ext
    have eq : g = (latePrime:O a) := List.mem_singleton.mp (late_above a ▸ hx)
    subst g
    rfl

lemma late_norm (a : Side) : Algebra.norm ℤ (latePrime:O a) = (latePrime:ℤ)^4 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,Int.cast_pow,Int.cast_natCast]
  change Algebra.norm ℚ (algebraMap (O a) (K a) (latePrime:O a)) = _
  rw [map_natCast,Algebra.norm_natCast,degree]

lemma late_residue_square (a : Side) (m : ℕ) :
    Global.SquareAt (ideal (latePlace a).g) (m:O a) := by
  let I := ideal (latePlace a).g
  let R := O a ⧸ I
  let q := Ideal.Quotient.mk I
  let _ : I.IsMaximal := maximal (late_isPrime a)
  let _ : Field R := Ideal.Quotient.field I
  let _ : Finite R := Ring.HasFiniteQuotients.finiteQuotient
    (mt Ideal.span_singleton_eq_bot.mp (late_isPrime a).ne_zero)
  let _ := Fintype.ofFinite R
  have hz : (latePrime:R) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  let _ : CharP R latePrime := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hz
  let j := ZMod.castHom (dvd_refl latePrime) R
  have card : Fintype.card R = latePrime^4 := by
    rw [← Nat.card_eq_fintype_card,cardinal]
    change (Algebra.norm ℤ (latePrime:O a)).natAbs = _
    rw [late_norm,← Nat.cast_pow,Int.natAbs_natCast]
  have cont : ringChar R ≠ 2 := by rw [ringChar.eq R latePrime]; decide
  change IsSquare (q (m:O a))
  rw [map_natCast,← map_natCast j]
  by_cases hm : (m:ZMod latePrime) = 0
  · rw [hm,map_zero]
    exact IsSquare.zero
  rw [FiniteField.isSquare_iff cont ((map_ne_zero_iff j j.injective).mpr hm),card,← map_pow,
    show latePrime^4/2 = (latePrime-1)*((latePrime^3+latePrime^2+latePrime+1)/2) by decide +kernel,
    pow_mul,ZMod.pow_card_sub_one_eq_one hm,one_pow,map_one]

lemma late_unit (a : Side) {m : ℕ} (hm : ¬latePrime ∣ m) :
    (m:O a) ∉ ideal (latePlace a).g := by
  let I := ideal (latePlace a).g
  let _ : I.IsMaximal := maximal (late_isPrime a)
  let _ : Field (O a ⧸ I) := Ideal.Quotient.field I
  let j := Ideal.Quotient.mk I
  have hz : (latePrime:O a ⧸ I) = 0 := by
    rw [← map_natCast j]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  let _ : CharP (O a ⧸ I) latePrime := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hz
  intro h
  have e := Ideal.Quotient.eq_zero_iff_mem.mpr h
  change j (m:O a) = 0 at e
  rw [map_natCast,CharP.cast_eq_zero_iff _ latePrime] at e
  exact hm e

theorem late_rational_square (a : Side) {m : ℕ} (hm : ¬latePrime ∣ m) :
    IsSquare ((latePlace a).embed (m:K a)) := by
  let v := latePlace a
  have odd : (2:O a) ∉ ideal v.g := by simpa using late_unit a (m := 2) (by decide)
  let _ := maximal v.prime
  have h := (local_square_iff odd (late_unit a hm)).mpr (late_residue_square a m)
  simpa only [map_natCast] using (v.square_int (m:O a)).mpr h

theorem late_local_rational (a : Side) {m : ℕ} (hm : ¬latePrime ∣ m) :
    localize a latePrime (rat a m) = 1 := by
  funext v
  have eq : v = lateAbove a := Subsingleton.elim _ _
  subst v
  change sqMap (latePlace a).embed (cl ((m:ℕ):K a)) = 1
  rw [sqMap_cl,cl_eq]
  exact late_rational_square a hm

def thetaInt : (a : Side) → O a
  | .J => 16*(z .J)^3-36*(z .J)^2-40*(z .J)+73
  | .B => thetaB

lemma thetaInt_val (a : Side) : (thetaInt a : K a) = Global.theta a := by
  cases a <;> decide +kernel

lemma late_theta_unit (a : Side) : ¬(latePrime:O a) ∣ thetaInt a := by
  intro h
  have e := map_dvd (Algebra.norm ℤ) h
  rw [late_norm] at e
  have norm_value : (Algebra.norm ℤ (thetaInt a)).natAbs = if a = .J then 71 else 297 := by
    have hn : Algebra.norm ℤ (thetaInt a) = if a = .J then -71 else 297 := by
      apply Int.cast_injective (α:=ℚ)
      rw [norm a]
      cases a <;> decide +kernel
    rw [hn]
    cases a <;> decide
  rw [← Nat.cast_pow,← Int.dvd_natAbs,Int.natCast_dvd_natCast,norm_value] at e
  exact (not_le_of_gt (show (if a = .J then 71 else 297) < latePrime^4 by cases a <;> decide))
    (Nat.le_of_dvd (by cases a <;> decide) e)

def generalBranch (a : Side) (d : ℤ) := image (-(d:O a)*thetaInt a)

lemma late_branch_ne (a : Side) (u : Bool) :
    localize a latePrime (generalBranch a (baseTwist u true)) ≠ 1 := by
  intro h
  have eq := congrFun h (lateAbove a)
  let v := latePlace a
  let d := baseTwist u true
  let w : O a := -(d:O a)*thetaInt a
  have he : ¬ LocalSquare (ideal v.g) w := by
    apply Once.not_square v.prime.ne_zero (maximal v.prime).isPrime
    let m : ℤ := if u then 1501 else -19
    have hd : d = (latePrime:ℤ)*m := by cases u <;> decide
    refine ⟨-(m:O a)*thetaInt a,?_ ,?_⟩
    · unfold w
      rw [hd,Int.cast_mul,Int.cast_natCast]
      change -(↑latePrime * (m:O a))*thetaInt a = ↑latePrime * (-(m:O a)*thetaInt a)
      ring
    · intro hm
      rcases (maximal v.prime).isPrime.mem_or_mem hm with hm|hm
      · have k : (m:O a) ∈ ideal v.g := by simpa using (ideal v.g).neg_mem hm
        cases u
        · exact late_unit a (m := 19) (by decide) (by simpa [m] using (ideal v.g).neg_mem k)
        · exact late_unit a (m := 1501) (by decide) (by simpa [m] using k)
      · exact late_theta_unit a (Ideal.mem_span_singleton.mp hm)
  apply he
  apply (v.square_int w).mp
  change sqMap v.embed (cl (w:K a)) = 1 at eq
  rwa [sqMap_cl,cl_eq] at eq

lemma generalBranch_mul (a : Side) {d : ℤ} (nd : d ≠ 0) {m : ℕ} (nm : m ≠ 0) :
    generalBranch a (d*m) = generalBranch a d * rat a m := by
  have h : -(d:O a)*thetaInt a ≠ 0 := by
    intro e
    have ee := congrArg (algebraMap (O a) (K a)) e
    rw [map_mul,map_neg,map_intCast,map_zero] at ee
    change -(d:K a)*(thetaInt a:K a) = 0 at ee
    rw [thetaInt_val] at ee
    exact mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr nd)) (theta_ne_zero a) ee
  rw [generalBranch,generalBranch,rat,← img_mul h (Nat.cast_ne_zero.mpr nm)]
  congr 1
  push_cast
  ring

theorem late_kummer_transport (a : Side) (u : Bool) {m : ℕ} (hm : ¬latePrime ∣ m)
    (U V : Subgroup (Fibre a latePrime)) [Finite U] [Finite V]
    (dimU : Nat.card U ≤ 2) (dimV : Nat.card V ≤ 2)
    (old : localize a latePrime (generalBranch a (baseTwist u true)) ∈ V)
    (new : localize a latePrime (generalBranch a (baseTwist u true*m)) ∈ U) : U = V := by
  have nz : m ≠ 0 := fun e => hm (e ▸ dvd_zero _)
  rw [generalBranch_mul a (by cases u <;> decide) nz,map_mul,late_local_rational a hm,mul_one] at new
  exact line_eq _ (late_branch_ne a u) dimU dimV new old

#print axioms late_kummer_transport
end
end Seven.Tower.Uniform
