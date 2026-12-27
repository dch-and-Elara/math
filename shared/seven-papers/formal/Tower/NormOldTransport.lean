import Tower.NormJacobian
import Tower.NormLocalProfiles
import Tower.NormInertUnit
import Tower.NormOldTwists
import Tower.SeedClass

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm
noncomputable section
attribute [local instance] Primes.Data.normNumberField

variable (D : Primes.Data) (n : ℕ) (v : D.AllPlaces n)

def localRat : ℚ →+* placeField D n v :=
  (algebraMap (D.K n) (placeField D n v)).comp (algebraMap ℚ (D.K n))

theorem unit_character_trivial (u : ℚ) (square : IsSquare (localRat D n v u))
    (g : placeGal D n v) : RationalSites.character u (placeRestrict D n v g).val = false := by
  obtain ⟨x,hx⟩ := square
  let z := placeIncl D n v (RationalSites.root u)
  let y := algebraMap (placeField D n v) (placeClosure D n v) x
  have hz : z^2 = y^2 := by
    dsimp [z,y]
    rw [← map_pow,← map_pow,RationalSites.sq,sq,← hx]
    rw [IsScalarTower.algebraMap_apply ℚ (D.K n) Primes.Data.L,AlgHom.commutes,
      IsScalarTower.algebraMap_apply (D.K n) (placeField D n v)]
    rfl
  have stable : g z = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h | h
    · rw [h]; exact g.commutes x
    · rw [h,map_neg,g.commutes]
  classical
  exact decide_eq_false (fun h => h ((placeIncl D n v).injective
    ((place_commutes D n v g _).trans stable)))

/-- Multiplying the twist by a square in the actual completion gives
the same local action on the affine Picard group. -/
theorem localAct_square_twist {d u : ℚ} (hd : d ≠ 0) (hu : u ≠ 0)
    (square : IsSquare (localRat D n v u)) (g : placeGal D n v) :
    (actual D n (d*u)).localAct v g = (actual D n d).localAct v g := by
  change Coeff.signedAct (placeAction D n v)
      (fun t => RationalSites.character (d*u) (placeRestrict D n v t).val) g =
    Coeff.signedAct (placeAction D n v)
      (fun t => RationalSites.character d (placeRestrict D n v t).val) g
  have e := character_product hd hu (placeRestrict D n v g).val
  rw [unit_character_trivial D n v u square g,Bool.xor_false] at e
  simp only [Coeff.signedAct,e]

/-- The transport preserves the left and right local point groups, the
induced group and the two norm coordinates at once. The relative step
character stays fixed. -/
theorem completion_square_twist {d u : ℚ} (hd : d ≠ 0) (hu : u ≠ 0)
    (square : IsSquare (localRat D n v u)) :
    (actual D n (d*u)).completion (D.stepSign n) v =
      (actual D n d).completion (D.stepSign n) v := by
  let hc : placeGal D n v → Bool := fun g => D.stepSign n (placeRestrict D n v g)
  let a : placeGal D n v → Pic (placeClosure D n v) →+ Pic (placeClosure D n v) :=
    (actual D n (d*u)).localAct v
  let b : placeGal D n v → Pic (placeClosure D n v) →+ Pic (placeClosure D n v) :=
    (actual D n d).localAct v
  change Coeff.pointModel a hc = Coeff.pointModel b hc
  exact congrArg (fun σ => Coeff.pointModel σ hc)
    (show a = b from funext (localAct_square_twist D n v hd hu square))

theorem tested_square_twist {d u : ℚ} (hd : d ≠ 0) (hu : u ≠ 0)
    (square : IsSquare (localRat D n v u)) (r : Row)
    (seed : ((actual D n d).completion (D.stepSign n) v).Tested r) :
    ((actual D n (d*u)).completion (D.stepSign n) v).Tested r :=
  (completion_square_twist D n v hd hu square).symm ▸ seed

theorem applicable_square_twist {d u : ℚ} (hd : d ≠ 0) (hu : u ≠ 0)
    (square : IsSquare (localRat D n v u)) {p : ℕ} {r : Row} (row : SeedPair p r)
    (seed : row.Applicable ((actual D n d).completion (D.stepSign n) v)) :
    row.Applicable ((actual D n (d*u)).completion (D.stepSign n) v) :=
  (completion_square_twist D n v hd hu square).symm ▸ seed

theorem square_at_infinite (w : NumberField.InfinitePlace (D.K n)) {u : ℚ} (pos : 0 ≤ u) :
    IsSquare (localRat D n (.inl w) u) := by
  let t : w.Completion := localRat D n (.inl w) u
  change IsSquare t
  by_cases real : w.IsReal
  · let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal real
    have he : e t = (u : ℝ) := map_ratCast (e.toRingHom.comp (localRat D n (.inl w))) u
    have hs : IsSquare (e t) := by
      rw [he,Real.isSquare_iff]
      exact_mod_cast pos
    simpa using hs.map e.symm.toRingHom
  · let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp real)
    simpa using (IsAlgClosed.isSquare (e t)).map e.symm.toRingHom

theorem square_of_padic_int {p : ℕ} [Fact p.Prime]
    (incl : ℤ_[p] →+* placeField D n v) {t : ℕ} (square : IsSquare (t : ℤ_[p])) :
    IsSquare (localRat D n v (t : ℚ)) := by
  have hs := square.map incl
  simpa only [map_natCast] using hs

end
#print axioms localAct_square_twist
#print axioms tested_square_twist
#print axioms applicable_square_twist
#print axioms square_at_infinite
#print axioms square_of_padic_int
end Seven.Tower.Jacobian

namespace Seven.Tower.Norm
open Seven.Descent Seven.Descent.Global Finset
noncomputable section

theorem monicQuartic_scale {F : Type} [CommRing F] (a : Side) (d u x : F) :
    monicQuartic a (d*u^2) (u^2*x) = u^8 * monicQuartic a d x := by
  cases a <;> unfold monicQuartic <;> ring

theorem monic_point_scale {F : Type} [CommRing F] (a : Side) (d u x y : F)
    (eq : y^2 = x * monicQuartic a d x) :
    (u^5*y)^2 = (u^2*x) * monicQuartic a (d*u^2) (u^2*x) := by
  rw [monicQuartic_scale,mul_pow,eq]
  ring

theorem scale_factor_class {F : Type} [Field F] {u : F} (hu : u ≠ 0) (d x θ : F) :
    cl (u^2*x - (d*u^2)*θ) = cl (x-d*θ) := by
  rw [show u^2*x-(d*u^2)*θ = u^2*(x-d*θ) by ring]
  by_cases h : x-d*θ = 0
  · simp [h]
  · rw [cl_mul (pow_ne_zero _ hu) h,(cl_eq _).mpr (IsSquare.sq u),one_mul]

theorem branch_factor_unit {a : Side} {p : ℕ} (d : Global.K a) (hd : d ≠ 0) (t : ℤ)
    (ht : t ≠ 0) (unit : localize a p (cl (t : Global.K a)) = 1) :
    localize a p (cl (-(d*(t : Global.K a))*Global.theta a)) =
      localize a p (cl (-d*Global.theta a)) := by
  have h : -d*Global.theta a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hd) (theta_ne_zero _)
  rw [show -(d*(t : Global.K a))*Global.theta a = (t : Global.K a)*(-d*Global.theta a) by ring,
    cl_mul (Int.cast_ne_zero.mpr ht) h,map_mul,unit,one_mul]

theorem branch_at85121_unit (d : Global.K .J) (hd : d ≠ 0) (t : ℤ)
    (unit : ¬ (85121 : ℤ) ∣ t) :
    localize .J 85121 (cl (-(d*(t : Global.K .J))*Global.theta .J)) =
      localize .J 85121 (cl (-d*Global.theta .J)) :=
  branch_factor_unit d hd t (fun h => unit (h.symm ▸ dvd_zero _)) (unit_at85121 t unit)

/-- Hensel on each odd prime with a recorded square residue. -/
theorem packet_square_at_odd (D : Primes.Data) {p : ℕ} [Fact p.Prime] (odd : p ≠ 2)
    (s : Finset ℕ) (roots : ∀ i ∈ s, ∃ r : ℤ, ¬ (p : ℤ) ∣ r ∧
      (p : ℤ) ∣ ((D.P i * D.Q i : ℕ) : ℤ) - r^2) :
    IsSquare (integralPacket D s : ℤ_[p]) := by
  classical
  rw [integralPacket,Nat.cast_prod]
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    obtain ⟨r,hr,he⟩ := roots i (mem_insert_self _ _)
    have h := old_unit_square odd _ r hr he
    simpa only [Int.cast_natCast] using h.mul (ih fun j hj => roots j (mem_insert_of_mem hj))

theorem packet_square_at_real (D : Primes.Data) (s : Finset ℕ) :
    IsSquare (integralPacket D s : ℝ) :=
  Real.isSquare_iff.mpr (Nat.cast_nonneg _)

theorem packet_square_at_two (D : Primes.Data) (s : Finset ℕ)
    (residue : ∀ i ∈ s, (8 : ℤ) ∣ (((D.P i * D.Q i : ℕ) : ℤ) - 1)) :
    IsSquare (integralPacket D s : @PadicInt 2 ⟨by decide⟩) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  classical
  rw [integralPacket,Nat.cast_prod]
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have h := Padic.scalar_two ((D.P i * D.Q i : ℕ) : ℤ) 1 (by decide)
      (by simpa using residue i (mem_insert_self _ _))
    simpa only [Int.cast_natCast] using h.mul (ih fun j hj => residue j (mem_insert_of_mem hj))

theorem packet_unit_at85121 (D : Primes.Data) (avoid : ¬ D.good 85121) (s : Finset ℕ) :
    ¬ (85121 : ℤ) ∣ (integralPacket D s : ℤ) := by
  have hp : Nat.Prime 85121 := by norm_num
  intro hd
  have hnat : 85121 ∣ integralPacket D s := by exact_mod_cast hd
  obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hnat
  rcases hp.dvd_mul.mp hi with h | h
  · have e := ((Nat.dvd_prime (D.prP i)).mp h).resolve_left hp.ne_one
    exact avoid (e.symm ▸ (D.ok (2*i)).1)
  · have e := ((Nat.dvd_prime (D.prQ i)).mp h).resolve_left hp.ne_one
    exact avoid (e.symm ▸ (D.ok (2*i+1)).1)

theorem packet_at85121 (D : Primes.Data) (avoid : ¬ D.good 85121) (s : Finset ℕ) :
    localize .J 85121 (cl (integralPacket D s : Global.K .J)) = 1 := by
  exact_mod_cast unit_at85121 (integralPacket D s) (packet_unit_at85121 D avoid s)

end
#print axioms monic_point_scale
#print axioms scale_factor_class
#print axioms branch_at85121_unit
#print axioms packet_square_at_odd
#print axioms packet_square_at_two
#print axioms packet_at85121
end Seven.Tower.Norm

namespace Seven.Tower.SignAction
open Primes.Data
noncomputable section

/-- A chosen Frobenius gives the seed's rational residue at every
prime cyclotomic factor of the fixed field that is present. -/
theorem Fixed.seed_residue {N : IntermediateField ℚ L} (T : Fixed N) {p q : ℕ}
    [Fact q.Prime] (h : T.good p) (ne : q ≠ p) (ns : q ≠ seed (side p))
    (z : O) (hz : IsPrimitiveRoot z q) (mem : z.val ∈ N) : p % q = seed (side p) % q := by
  obtain ⟨P,hP⟩ := h.2.2
  obtain ⟨Q,hQ⟩ := T.atSeed (side p)
  have a := cyclotomic hz h.1 ne hP mem
  have b := cyclotomic hz (Fixed.seed_prime _) ns hQ mem
  have hq : q.Prime := Fact.out
  exact hz.pow_inj (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos) (a.symm.trans b)

theorem cyclotomic_eight {N : IntermediateField ℚ L} {p : ℕ} {P : Ideal O} {g : Aut}
    (hp : p.Prime) (odd : 2 ≠ p) (h : AtPrime N p P g) {z : O}
    (hz : IsPrimitiveRoot z 8) (mem : z.val ∈ N) : act g z = z^(p%8) := by
  let _ : P.IsPrime := h.1
  let ρ := Ideal.Quotient.mk P
  have minus : z^4 = -1 := by
    have e : (z^4)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    exact (sq_eq_one_iff.mp e).resolve_left (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have nz : (2 : O ⧸ P) ≠ 0 := by
    intro h0
    apply nonzero hp h.1 h.2.1 (show Nat.Prime 2 by decide) odd
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ ((2 : ℕ) : O) = 0
    rw [map_natCast]
    exact h0
  have e4 : (ρ z)^4 ≠ 1 := by
    rw [← map_pow,minus,map_neg,map_one]
    exact fun h0 => nz (by linear_combination -h0)
  have e8 : (ρ z)^8 = 1 := by rw [← map_pow,hz.pow_eq_one,map_one]
  have hr : IsPrimitiveRoot (ρ z) 8 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hd := orderOf_dvd_iff_pow_eq_one.mpr e8
    by_contra hn
    have hl := Nat.le_of_dvd (by decide : 0 < 8) hd
    have aux : ∀ i : Fin 9, (i : ℕ) ∣ 8 → (i : ℕ) ≠ 8 → (i : ℕ) ∣ 4 := by decide
    exact e4 (orderOf_dvd_iff_pow_eq_one.mp
      (aux ⟨orderOf (ρ z),Nat.lt_succ_of_le hl⟩ hd hn))
  have hw : act g z ^ 8 = 1 := by
    apply Subtype.ext
    change g z.val ^ 8 = 1
    rw [← map_pow,show z.val^8 = 1 from congrArg Subtype.val hz.pow_eq_one,map_one]
  obtain ⟨i,hi,he⟩ := hz.eq_pow_of_pow_eq_one hw
  rw [← he]
  apply congrArg (z^·)
  apply hr.pow_inj hi (Nat.mod_lt _ (by decide))
  have ep : (ρ z)^(p%8) = (ρ z)^p := by
    rw [← IsPrimitiveRoot.iff_orderOf.mp hr,pow_mod_orderOf]
  rw [← map_pow,he,ep]
  exact h.2.2 z _ mem rfl

theorem Fixed.seed_residue_eight {N : IntermediateField ℚ L} (T : Fixed N) {p : ℕ}
    (h : T.good p) (z : O) (hz : IsPrimitiveRoot z 8) (mem : z.val ∈ N) : p%8 = 5 := by
  obtain ⟨P,hP⟩ := h.2.2
  obtain ⟨Q,hQ⟩ := T.atSeed (side p)
  have large : 2 ≠ p := by rcases h.2.1 with h|h|h <;> omega
  have ns : 2 ≠ seed (side p) := by cases side p <;> decide
  have e := hz.pow_inj (Nat.mod_lt p (by decide)) (Nat.mod_lt (seed (side p)) (by decide))
    ((cyclotomic_eight h.1 large hP hz mem).symm.trans
      (cyclotomic_eight (Fixed.seed_prime _) ns hQ hz mem))
  have es : seed (side p)%8 = 5 := by cases side p <;> decide
  exact e.trans es

theorem Fixed.packet_square_two {N : IntermediateField ℚ L} (T : Fixed N)
    (D : Primes.Data) (selected : ∀ p, D.good p → T.good p)
    (z : O) (hz : IsPrimitiveRoot z 8) (mem : z.val ∈ N) (s : Finset ℕ) :
    IsSquare (Norm.integralPacket D s : @PadicInt 2 ⟨by decide⟩) := by
  apply Norm.packet_square_at_two D s
  intro i _
  have a := T.seed_residue_eight (selected _ (D.ok (2*i)).1) z hz mem
  have b := T.seed_residue_eight (selected _ (D.ok (2*i+1)).1) z hz mem
  have ab : (D.P i * D.Q i)%8 = 1 := by
    rw [Nat.mul_mod (D.P i) (D.Q i) 8,Primes.Data.P,Primes.Data.Q,a,b]
  have he := (ZMod.natCast_eq_natCast_iff' _ 1 8).mpr ab
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
  simpa only [Int.cast_sub,Int.cast_one,Int.cast_natCast,Nat.cast_one,sub_eq_zero] using he

theorem Fixed.pair_residue {N : IntermediateField ℚ L} (T : Fixed N)
    (D : Primes.Data) (selected : ∀ p, D.good p → T.good p) (colors : D.side = side)
    {q : ℕ} [Fact q.Prime] (small : q < 797) (z : O) (hz : IsPrimitiveRoot z q)
    (mem : z.val ∈ N) (i : ℕ) : (D.P i*D.Q i)%q = 941257%q := by
  have p : T.good (D.P i) := selected _ (D.ok (2*i)).1
  have r : T.good (D.Q i) := selected _ (D.ok (2*i+1)).1
  have size {p : ℕ} (hp : T.good p) : q ≠ p := by rcases hp.2.1 with h|h|h <;> omega
  have seed_size (b) : q ≠ seed b := by cases b <;> simp [seed] <;> omega
  have cp : side (D.P i) = false := by rw [← colors]; exact (D.ok (2*i)).2.trans (Primes.Data.colorP i)
  have cq : side (D.Q i) = true := by rw [← colors]; exact (D.ok (2*i+1)).2.trans (Primes.Data.colorQ i)
  rw [Nat.mul_mod (D.P i) (D.Q i),T.seed_residue p (size p) (seed_size _) z hz mem,
    T.seed_residue r (size r) (seed_size _) z hz mem,cp,cq]
  exact (Nat.mul_mod 797 1181 q).symm

theorem Fixed.packet_square_odd {N : IntermediateField ℚ L} (T : Fixed N)
    (D : Primes.Data) (selected : ∀ p, D.good p → T.good p) (colors : D.side = side)
    {p : ℕ} [Fact p.Prime] (old : p = 3 ∨ p = 11 ∨ p = 19 ∨ p = 71 ∨ p = 79)
    (z : O) (hz : IsPrimitiveRoot z p) (mem : z.val ∈ N) (s : Finset ℕ) :
    IsSquare (Norm.integralPacket D s : ℤ_[p]) := by
  have odd : p ≠ 2 := by rcases old with h|h|h|h|h <;> omega
  have small : p < 797 := by rcases old with h|h|h|h|h <;> omega
  obtain ⟨r,hr,he⟩ : ∃ r : ℤ, ¬ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ (941257 : ℤ)-r^2 := by
    rcases old with rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨9,by decide,by decide⟩
    · exact ⟨29,by decide,by decide⟩
  apply Norm.packet_square_at_odd D odd s
  intro i _
  refine ⟨r,hr,?_⟩
  have e := (ZMod.natCast_eq_natCast_iff' _ 941257 p).mpr
    (T.pair_residue D selected colors small z hz mem i)
  have hs := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast at hs ⊢
  rw [Nat.cast_mul] at e
  rw [e]
  exact hs

end
#print axioms Fixed.seed_residue
#print axioms Fixed.packet_square_two
#print axioms Fixed.packet_square_odd
end Seven.Tower.SignAction
