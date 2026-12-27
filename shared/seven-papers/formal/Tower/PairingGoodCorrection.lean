import Tower.PairingGoodQuadratic

/-! Integrality of the specified global correction after localization
at every exterior prime with common nonsplit character. -/
namespace Seven.Tower.Pairing
open RationalSites Primes.Data
noncomputable section

namespace PairSeed
variable {p : ℕ} [hp : Fact p.Prime]

private theorem outside_correction_coefficients (s : PairSeed) (ho : ¬ p ∣ s.supportProduct) :
    PadicUnit p s.correctionConstant ∧
    (∃ x : ℤ_[p], (x : ℚ_[p]) = algebraMap ℚ ℚ_[p] s.correctionScale) ∧
    PadicUnit p (s.correctionConstant^2 - s.correctionScale^2*(s.a*s.b)) := by
  have unitOf (n : ℕ) (h : n ∣ s.supportProduct) : PadicUnit p (n : ℚ) :=
    PadicUnit.natCast (fun h' => ho (h'.trans h))
  have h32 : PadicUnit p 32 := PadicUnit.natCast (n:=32) (by
    rw [show (32:ℕ) = 2^5 by decide]
    intro h
    exact ho ((hp.out.dvd_of_dvd_pow h).trans (by cases s <;> decide)))
  have h255 : PadicUnit p 255 := unitOf 255 (by cases s <;> decide)
  have h3 : PadicUnit p 3 := unitOf 3 (by cases s <;> decide)
  have h108 : PadicUnit p (-108) := by
    have h4 : PadicUnit p 4 := by
      have h := unitOf 2 (by cases s <;> decide)
      convert h.mul h using 1; norm_num
    convert (h4.mul ((h3.mul h3).mul h3)).neg using 1; norm_num
  cases s with
  | minus79 =>
    have h := outside_minus_correction ho
    refine ⟨h,⟨0,by simp [correctionScale]⟩,?_⟩
    simpa [correctionConstant,correctionScale,pow_two] using h.mul h
  | common85121 =>
    refine ⟨PadicUnit.one,⟨0,by simp [correctionScale]⟩,?_⟩
    simpa [correctionConstant,correctionScale] using (PadicUnit.one (p:=p))
  | positive85121 =>
    obtain ⟨x,hx⟩ := h3.div (h32.mul (unitOf 85121 (by decide)))
    refine ⟨h255.div h32,⟨x,hx⟩,?_⟩
    convert h108 using 1; norm_num [correctionConstant,correctionScale,a,b]
  | positive3617 =>
    obtain ⟨x,hx⟩ := h3.div (h32.mul (unitOf 3617 (by decide)))
    refine ⟨h255.div h32,⟨x,hx⟩,?_⟩
    convert h108 using 1; norm_num [correctionConstant,correctionScale,a,b]

namespace GoodQuadratic
variable {s : PairSeed} (T : s.GoodQuadratic p)

/-- Both actual localized correction factors are units already in the
base valuation ring. Their product is checked from the specified
cochain, including the two different constant negative-seed choices. -/
theorem correction_units (T : s.GoodQuadratic p) (ho : ¬ p ∣ s.supportProduct) :
    let v := finitePlace p hp.out
    ∃ u ubar : ℤ_[p]ˣ,
      Jacobian.incl v s.correction = algebraMap (completion v) _ ((u : ℤ_[p]) : ℚ_[p]) ∧
      Jacobian.incl v s.correctionConjugate = algebraMap (completion v) _ ((ubar : ℤ_[p]) : ℚ_[p]) := by
  let v := finitePlace p hp.out
  let i := algebraMap (completion v) (LocalClosure v)
  let r : ℚ_[p] := T.ratio * (T.radicand : ℚ_[p])
  have hr : r^2 = algebraMap ℚ ℚ_[p] (s.a*s.b) := by
    rw [show r^2 = (T.ratio^2 * (T.radicand : ℚ_[p])) * (T.radicand : ℚ_[p]) by unfold r; ring,
      T.ratio_sq,T.right_eq,map_mul]
  obtain ⟨a,ha⟩ := (s.outside_units ho).2.1
  have hnorm : ‖r‖ ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (norm_nonneg r) (by decide : 2 ≠ 0)).mp
    rw [← norm_pow,hr,map_mul,← ha,← T.right_eq,norm_mul,← PadicInt.norm_def,
      ← PadicInt.norm_def,PadicInt.isUnit_iff.mp a.isUnit,PadicInt.isUnit_iff.mp T.rightUnit.isUnit,one_mul]
  let R : ℤ_[p] := ⟨r,hnorm⟩
  obtain ⟨⟨c,hc⟩,⟨l,hl⟩,⟨n,hn⟩⟩ := s.outside_correction_coefficients ho
  let z : ℤ_[p] := (c : ℤ_[p])+l*R
  let zbar : ℤ_[p] := (c : ℤ_[p])-l*R
  have hR : (R : ℚ_[p]) = r := rfl
  have hz : (z : ℚ_[p]) = algebraMap ℚ ℚ_[p] s.correctionConstant +
      algebraMap ℚ ℚ_[p] s.correctionScale*r := by
    rw [show (z : ℚ_[p]) = _ by exact PadicInt.coe_add _ _,PadicInt.coe_mul,hc,hl,hR]
  have hzbar : (zbar : ℚ_[p]) = algebraMap ℚ ℚ_[p] s.correctionConstant -
      algebraMap ℚ ℚ_[p] s.correctionScale*r := by
    rw [show (zbar : ℚ_[p]) = _ by exact PadicInt.coe_sub _ _,PadicInt.coe_mul,hc,hl,hR]
  have hmul : z*zbar = (n : ℤ_[p]) := by
    apply Subtype.coe_injective (p:=fun x : ℚ_[p] => ‖x‖ ≤ 1)
    change ((z*zbar : ℤ_[p]) : ℚ_[p]) = ((n : ℤ_[p]) : ℚ_[p])
    rw [PadicInt.coe_mul,hz,hzbar,hn]
    rw [show ∀ x y : ℚ_[p], (x+y)*(x-y) = x^2-y^2 by intro x y; ring,mul_pow,hr]
    simp only [map_sub,map_mul,map_pow]
  obtain ⟨hzu,hzbu⟩ := (Commute.all z zbar).isUnit_mul_iff.mp (hmul.symm ▸ n.isUnit)
  have loc (q : ℚ) : Jacobian.incl v (algebraMap ℚ L q) =
      i (algebraMap ℚ (completion v) q) := by rw [AlgHom.commutes,IsScalarTower.algebraMap_apply ℚ (completion v)]
  let rK : completion v := r
  let qK : completion v := T.ratio
  let dK : completion v := (T.radicand : ℚ_[p])
  have hprod : Jacobian.incl v (root s.a*root s.b) = i rK := by
    rw [map_mul]
    change s.localA v*s.localB v = i rK
    have hcmp : s.localA v = i qK * s.localB v := T.rootCompare
    have hsq : (s.localB v)^2 = i dK := T.embedding_square
    rw [hcmp,mul_assoc,← pow_two,hsq,← map_mul]
    rfl
  refine ⟨hzu.unit,hzbu.unit,?_,?_⟩
  · rw [hzu.unit_spec,correction,map_add,map_mul,loc,loc,hprod,← map_mul,← map_add]
    exact congrArg i hz.symm
  · rw [hzbu.unit_spec,correctionConjugate,map_sub,map_mul,loc,loc,hprod,← map_mul,← map_sub]
    exact congrArg i hzbar.symm

/-- The actual correction at the nonidentity pair has an integral
representative under the same quadratic embedding as the moved functions. -/
theorem correction_conjugate_in_intEmbedding (ho : ¬ p ∣ s.supportProduct) :
    ∃ ε : T.IntQuadˣ, T.intEmbedding ε = Jacobian.incl (finitePlace p hp.out) s.correctionConjugate := by
  obtain ⟨_,ubar,_,hb⟩ := T.correction_units ho
  refine ⟨ubar.map (algebraMap ℤ_[p] T.IntQuad).toMonoidHom,?_⟩
  change T.intEmbedding (algebraMap ℤ_[p] T.IntQuad (ubar : ℤ_[p])) = _
  rw [T.intEmbedding_scalar,← hb]

end GoodQuadratic
end PairSeed

#print axioms PairSeed.GoodQuadratic.correction_units
#print axioms PairSeed.GoodQuadratic.correction_conjugate_in_intEmbedding
end
end Seven.Tower.Pairing
