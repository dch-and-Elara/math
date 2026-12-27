import Tower.PacketMarked
import Tower.PacketLocal

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Uniform Seven.Tower.Primes
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.FixedField
open Seven.Tower.SignAction (nonsquare)
noncomputable section

variable {B : Built} (F : FullPrimeFamily B) {p : ℕ}
  {C : Norm.Coeff rational} {h : Compatible C} {d : ℤ}

lemma branch_eq (a : Side) (d : ℤ) :
    generalBranch a d = cl (-(d:K a)*theta a) := by
  change cl (algebraMap (O a) (K a) (-(d : O a) * thetaInt a)) = _
  rw [map_mul,map_neg,map_intCast]
  exact congrArg cl (congrArg (-(d:K a) * ·) (thetaInt_val a))

def atNorm (hp : F.family.D.good p) (a : Side) : Class a →* Sign :=
  (@rationalUnitSign p ⟨F.family.D.prime p hp⟩).comp (normMap a)

lemma jBranch {E : Etale h .J d} (z : Fresh E p Coord)
    (hp : F.family.D.good p) (hd : (p:ℤ) ∣ d) (ht : ¬(p:ℤ)^2 ∣ d)
    (e : z.restrict = (ordChar (F.family.inert p hp)).prod (atNorm F hp .J)) :
    coord true false ∈ z.image := by
  have x := z.branch
  rw [← branch_eq,e] at x
  have hv := branch_val (F.family.D.prime p hp)
    (lt_of_lt_of_le (by decide) (F.family.prime_large hp))
    (F.family.inert p hp) (dvd_refl _) (vbit_self (F.family.inert p hp)) hd ht
  have nd : d ≠ 0 := by rintro rfl; exact ht (dvd_zero _)
  change (tok (vbit (p:O .J) (generalBranch .J d)), atNorm F hp .J (generalBranch .J d)) ∈ _ at x
  rw [hv,atNorm,MonoidHom.comp_apply,F.branch_norm_sign hp nd] at x
  exact x

variable {n : ℕ} {v : Index n → ℕ} (good : ∀ i, F.family.D.good (v i))
  {i : Index n}

lemma bBranch {E : Etale h .B d} (z : Fresh E (v i) SplitCoord)
    (hd : (v i:ℤ) ∣ d) (ht : ¬(v i:ℤ)^2 ∣ d)
    (c : BCoordinates (fun j => F.family.split (v j) (good j)) i)
    (e : z.restrict = c.map)
    (nr : c.normUnit = atNorm F (good i) .B)
    (reduce : ∀ x : O .B, ¬ F.family.gen (v i) ∣ x →
      c.unit false (image x) = tok (nonsquare (FirstPair.principal (F.family.gen (v i))) x)) :
    branchCoord ∈ z.image := by
  have x := z.branch
  rw [← branch_eq,e] at x
  let s := F.family.split (v i) (good i)
  have hl : 297 < v i := lt_of_lt_of_le (by decide) (F.family.prime_large (good i))
  have hp := F.family.D.prime _ (good i)
  have left := branch_val hp hl s.left s.left_dvd s.rat_bits.1 hd ht
  have right := branch_val hp hl s.right s.right_dvd s.rat_bits.2 hd ht
  have l := unit_mark F (good i) hd ht _ (c.rat_unit i false) reduce
  have r := c.norm_rule (generalBranch .B d)
  have nd : d ≠ 0 := by rintro rfl; exact ht (dvd_zero _)
  rw [l,one_mul,nr,atNorm,MonoidHom.comp_apply,F.branch_norm_sign (good i) nd] at r
  change ((tok (vbit (F.family.gen (v i)) (generalBranch .B d)),c.unit false (generalBranch .B d)),
    (tok (vbit s.mate (generalBranch .B d)),c.unit true (generalBranch .B d))) ∈ z.image at x
  rw [left,right,l,r] at x
  exact x

end
#print axioms jBranch
#print axioms bBranch
end Seven.Tower.Curves
