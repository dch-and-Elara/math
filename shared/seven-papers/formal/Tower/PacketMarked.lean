import Tower.PacketBits
import Tower.UniformBranchSigns
import Tower.UniformSeedSigns

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Uniform Seven.Tower.Primes
open Seven.Tower.SignAction Seven.Tower.FixedField
noncomputable section

variable {B : Built} (F : FullPrimeFamily B) {p : ℕ}

lemma marked_card (hp : F.family.D.good p) :
    Nat.card ((O .B) ⧸ ideal (F.family.gen p)) = p^2 := by
  rw [← Ideal.absNorm_eq_natCard,ideal,Ideal.absNorm_span_singleton]
  have e : Algebra.norm ℤ (F.family.gen p) = (p:ℤ)^2 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int]
    push_cast
    exact (F.family.arithmetic p hp).2.1
  rw [e]
  simp

lemma marked_square (hp : F.family.D.good p) (k : ℤ) :
    FirstPair.SquareAt (FirstPair.principal (F.family.gen p)) (-(k:O .B)*thetaInt .B) := by
  let I := ideal (F.family.gen p)
  let _ : I.IsMaximal := maximal (F.family.split p hp).left
  let _ := Ideal.Quotient.field I
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  let _ : CharP (O .B ⧸ I) p :=
    above_char (F.family.D.prime p hp) (F.family.split p hp).left (F.family.split p hp).left_dvd
  let j := ZMod.castHom (dvd_refl p) (O .B ⧸ I)
  have h := Norm.quadratic_square (F.family.arithmetic p hp).1.1 j (marked_card F hp)
    ((-k:ℤ) : ZMod p)
  rw [map_intCast,Int.cast_neg] at h
  change IsSquare (Ideal.Quotient.mk I (-(k:O .B)*thetaInt .B))
  rw [map_mul,map_neg,map_intCast]
  exact h.mul (F.family.arithmetic p hp).2.2.2

lemma unit_mark (hp : F.family.D.good p) {d : ℤ} (hd : (p:ℤ) ∣ d) (ht : ¬(p:ℤ)^2 ∣ d)
    (U : Class .B →* Sign) (ratP : U (rat .B p) = 1)
    (reduce : ∀ x : O .B, ¬ F.family.gen p ∣ x →
      U (image x) = tok (nonsquare (FirstPair.principal (F.family.gen p)) x)) :
    U (generalBranch .B d) = 1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : ¬(p : ℤ) ∣ k := by rintro ⟨t,rfl⟩;exact ht ⟨t,by ring⟩
  have hp' := F.family.D.prime p hp
  have hu := branch_unit hp' (lt_of_lt_of_le (by decide) (F.family.prime_large hp))
    (F.family.split p hp).left (F.family.split p hp).left_dvd hk
  have nz : -(k : O .B)*thetaInt .B ≠ 0 := fun e => hu (e.symm ▸ dvd_zero _)
  have eq : -(((p:ℤ)*k:ℤ) : O .B)*thetaInt .B = (p:O .B)*(-(k:O .B)*thetaInt .B) := by
    push_cast; ring
  rw [generalBranch,eq,img_mul (Nat.cast_ne_zero.mpr hp'.ne_zero) nz,map_mul,reduce _ hu]
  have h : nonsquare (FirstPair.principal (F.family.gen p)) (-(k:O .B)*thetaInt .B) = false := by
    classical
    simp only [nonsquare,decide_eq_false_iff_not,not_not]
    exact marked_square F hp k
  rw [h,tok_false,mul_one]
  exact ratP

end
#print axioms unit_mark
end Seven.Tower.Curves
