import Tower.UniformDVR

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global NumberField IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false

variable {a : Side} (v : Place a)

abbrev residueField := O a ⧸ ideal v.g

local instance place_ideal_maximal : (ideal v.g).IsMaximal := maximal v.prime

local instance residueField_field : Field (residueField v) :=
  let _ := maximal v.prime
  Ideal.Quotient.field _

local instance residueField_finite : Finite (residueField v) :=
  Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp v.prime.ne_zero)

abbrev intoRing : O a →+* v.Ring := algebraMap _ _
abbrev completionIdeal : Ideal v.Ring := (ideal v.g).map (intoRing v)

lemma completionIdeal_maximal : (completionIdeal v).IsMaximal :=
  let _ := maximal v.prime
  AdicCompletion.isMaximal_map_of_le (ideal v.g) (ideal v.g) le_rfl (ideal v.g).fg_of_isNoetherianRing

lemma completionIdeal_span : completionIdeal v = Ideal.span {intoRing v v.g} := by
  simp only [completionIdeal,ideal,Ideal.map_span,Set.image_singleton]

lemma completionGenerator : Irreducible (intoRing v v.g) := by
  have nz : intoRing v v.g ≠ 0 := by
    intro e
    have ex : v.incl v.g = 0 := by rw [Place.incl,RingHom.comp_apply,e,map_zero]
    exact v.prime.ne_zero (v.inj (ex.trans v.incl.map_zero.symm))
  apply Prime.irreducible
  apply (Ideal.span_singleton_prime nz).mp
  rw [← completionIdeal_span]
  exact (completionIdeal_maximal v).isPrime

lemma completion_factor (x : v.Ring) (hx : x ≠ 0) :
    ∃ n : ℕ, Associated ((intoRing v v.g)^n) x := by
  classical
  let t := intoRing v v.g
  let J := completionIdeal v
  let _ : J.IsMaximal := completionIdeal_maximal v
  let _ : IsAdicComplete J v.Ring := AdicCompletion.isAdicComplete_self _ (ideal v.g).fg_of_isNoetherianRing
  let _ := isLocalRing_of_isAdicComplete_maximal J
  have ht : J = Ideal.span {t} := completionIdeal_span v
  have ex : ∃ n : ℕ, ¬ t^n ∣ x := by
    by_contra! h
    apply hx
    apply IsHausdorff.haus' (I := J)
    intro n
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,ht,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simpa using h n
  let n := Nat.find ex
  have hn := Nat.find_spec ex
  have pos : n ≠ 0 := by
    intro h
    exact hn (show t^n ∣ x by rw [h,pow_zero]; exact one_dvd _)
  have prev : t^(n-1) ∣ x := of_not_not (Nat.find_min ex (by omega : n-1 < n))
  obtain ⟨y,hy⟩ := prev
  have unit : IsUnit y := by
    by_contra h
    have hm : y ∈ maximalIdeal v.Ring := h
    rw [IsLocalRing.eq_maximalIdeal (show J.IsMaximal from inferInstance) |>.symm,ht,
      Ideal.mem_span_singleton] at hm
    apply hn
    simpa only [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n),← hy] using
      mul_dvd_mul (dvd_refl (t^(n-1))) hm
  obtain ⟨u,hu⟩ := unit
  exact ⟨n-1,u,by rw [hu,hy]⟩

instance completion_dvr : IsDiscreteValuationRing v.Ring :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨intoRing v v.g,completionGenerator v,fun hx => completion_factor v _ hx⟩

def reductionMap : v.Ring →+* residueField v := (AdicCompletion.evalOneₐ (ideal v.g)).toRingHom

lemma reductionMap_eval (x : O a) : reductionMap v (intoRing v x) = Ideal.Quotient.mk (ideal v.g) x :=
  rfl

def completionSign : v.Ringˣ →* Sign :=
  (residueSign (residueField v)).comp (Units.map (reductionMap v).toMonoidHom)

def localizationCoordinates {t : v.Ring} (ht : Irreducible t) : Class a →* Coord :=
  (squareCoordinates ht (completionSign v)).comp (sqMap v.embed)

open Classical in
lemma coordinate_unit {t : v.Ring} (ht : Irreducible t) (x : O a)
    (hx : ¬v.g ∣ x) :
    localizationCoordinates v ht (image x) =
      coord false (decide (¬Global.SquareAt (ideal v.g) x)) := by
  have hm := mt Ideal.mem_span_singleton.mp hx
  obtain ⟨u,hu⟩ := completion_unit hm
  have he : v.embed (x : K a) = algebraMap v.Ring v.L (u.val*t^0) := by
    rw [Place.embed_int,Place.incl,RingHom.comp_apply,pow_zero,mul_one,hu]
  have r : (Units.map (reductionMap v).toMonoidHom u).val = Ideal.Quotient.mk (ideal v.g) x :=
    (congrArg (reductionMap v) hu).trans (reductionMap_eval v x)
  change squareCoordinates ht (completionSign v) (sqMap v.embed (cl (x : K a))) = _
  rw [sqMap_cl,he,squareCoordinates_apply]
  change (1, residueSign _ (Units.map (reductionMap v).toMonoidHom u)) = _
  rw [residueSign_eq,r]
  rfl

lemma localUniformizer (p : ℕ) (mate : O a) (eq : (p:O a) = v.g*mate) (unit : ¬v.g ∣ mate) :
    Irreducible (intoRing v (p:O a)) := by
  rw [eq,map_mul]
  obtain ⟨u,hu⟩ := completion_unit (I := ideal v.g) (mt Ideal.mem_span_singleton.mp unit)
  exact (show Associated (intoRing v v.g) (intoRing v v.g * intoRing v mate) from
    ⟨u,by rw [hu]⟩).irreducible_iff.mp (completionGenerator v)

lemma coordinate_val {t : v.Ring} (ht : Irreducible t) (y : Class a) :
    (localizationCoordinates v ht y).1 = ordChar v.prime y := by
  obtain ⟨x,hx,rfl⟩ := integral_representative y
  let n := multiplicity v.g x
  obtain ⟨u,hu⟩ := pow_multiplicity_dvd v.g x
  have nf := FiniteMultiplicity.of_not_isUnit v.prime.not_isUnit hx
  have nd : ¬v.g ∣ u := by
    rintro ⟨z,rfl⟩
    apply nf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self n)
    exact ⟨z,by rw [hu,pow_succ,mul_assoc]⟩
  obtain ⟨U,hU⟩ := completion_unit (mt Ideal.mem_span_singleton.mp nd)
  obtain ⟨G,hG⟩ := IsDiscreteValuationRing.associated_of_irreducible v.Ring ht (completionGenerator v)
  have factor : v.embed (x : K a) = algebraMap v.Ring v.L (((G^n)*U : v.Ringˣ).val*t^n) := by
    rw [Place.embed_int,Place.incl,RingHom.comp_apply,hu,map_mul,map_pow,← hG,← hU,mul_pow]
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,n]
    ring_nf
  change (squareCoordinates ht (completionSign v) (sqMap v.embed (cl (x : K a)))).1 = _
  rw [sqMap_cl,factor,squareCoordinates_apply,ord_apply,vbit_image v.prime hx]
  have e : (n:ZMod 2) = if Even n then 0 else 1 := by
    rw [← ZMod.natCast_mod n 2]
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · simp [h,Nat.even_iff]
    · simp [h,Nat.even_iff]
  change Multiplicative.ofAdd (n : ZMod 2) = tok (!decide (Even n))
  rw [e]
  by_cases h : Even n <;> simp [h,tok]

#print axioms completion_dvr
#print axioms coordinate_unit
#print axioms coordinate_val
end
end Seven.Tower.Uniform
