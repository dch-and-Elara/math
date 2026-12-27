import Tower.UniformTraceTransport

namespace Seven.Tower.Uniform
open Polynomial
noncomputable section

section Model
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
  [I.IsMaximal] [HenselianRing R I]

/-- The two ordered root pairs in the common unramified quadratic ring.
Coordinates and conjugation stay fixed when the curve twist changes. -/
structure TraceFrame (I : Ideal R) where
  π : R
  coords : OddCoordinates I π
  σ : R ≃+* R
  marked : R
  other : R
  uniformizer_mem : π ∈ I
  uniformizer_ne : π ≠ 0
  odd : (2 : R) ∉ I
  involution : ∀ x, σ (σ x) = x
  preservesUnit : ∀ x, residueUnit I x → residueUnit I (σ x)
  preservesSign : ∀ x, coords.sign (σ x) = coords.sign x
  markedSquare : coords.sign marked = 1

/-- The local point-evaluation rule and the unit checks for one twist.
The local trace column is constructed from these data. -/
structure TraceModel (T : TraceFrame I) (s : R) (U : Subgroup SplitCoord) : Prop where
  eval : T.coords.SplitEvaluation T.σ T.marked T.other s U
  simple : residueUnit I (s*T.marked*(T.marked-T.σ T.marked)*
    (OddCoordinates.otherQuad T.σ T.other).eval T.marked)
  scalarSquare : T.coords.sign s = 1

def TraceFrame.polynomial (T : TraceFrame I) : R[X] :=
  (X - C T.marked) * (X * (X - C (T.σ T.marked)) * OddCoordinates.otherQuad T.σ T.other)

omit [IsDomain R] in
theorem TraceFrame.simple_of_separable (T : TraceFrame I) {s : R}
    (unit : residueUnit I s) (sep : (T.polynomial.map (Ideal.Quotient.mk I)).Separable) :
    residueUnit I (s*T.marked*(T.marked-T.σ T.marked)*
      (OddCoordinates.otherQuad T.σ T.other).eval T.marked) := by
  let q := Ideal.Quotient.mk I
  let Q := OddCoordinates.otherQuad T.σ T.other
  let _ := Ideal.Quotient.field I
  have root : (T.polynomial.map q).eval (q T.marked) = 0 := by simp [TraceFrame.polynomial,q]
  have ne := sep.eval₂_derivative_ne_zero (RingHom.id _) (x := q T.marked) (by rw [eval₂_id]; exact root)
  rw [eval₂_id, derivative_map] at ne
  have e : (T.polynomial.derivative.map q).eval (q T.marked) =
      q (T.marked*(T.marked-T.σ T.marked)*Q.eval T.marked) := by
    simp [TraceFrame.polynomial,derivative_mul,Q,eval_map,eval₂_at_apply]
  rw [e] at ne
  have en : s*T.marked*(T.marked-T.σ T.marked)*Q.eval T.marked =
      s*(T.marked*(T.marked-T.σ T.marked)*Q.eval T.marked) := by ring
  rw [en]
  exact OddCoordinates.unit_mul unit ne

omit [IsDomain R] in
theorem TraceFrame.other_unit_of_separable (T : TraceFrame I)
    (sep : (T.polynomial.map (Ideal.Quotient.mk I)).Separable) : residueUnit I T.other := by
  let q := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  have root : (T.polynomial.map q).eval 0 = 0 := by simp [TraceFrame.polynomial,q]
  have ne := sep.eval₂_derivative_ne_zero (RingHom.id _) (x := 0) (by rw [eval₂_id]; exact root)
  rw [eval₂_id,derivative_map] at ne
  intro zero
  apply ne
  change q T.other = 0 at zero
  simp [TraceFrame.polynomial,OddCoordinates.otherQuad,derivative_mul]
  exact .inr (.inr (.inl zero))

namespace TraceModel
variable {T : TraceFrame I} {s : R} {U : Subgroup SplitCoord}

omit [IsDomain R] in
theorem ofSeparable (eval : T.coords.SplitEvaluation T.σ T.marked T.other s U)
    (unit : residueUnit I s) (sep : (T.polynomial.map (Ideal.Quotient.mk I)).Separable)
    (scalarSquare : T.coords.sign s = 1) : TraceModel T s U :=
  ⟨eval,T.simple_of_separable unit sep,scalarSquare⟩

theorem exists_trace (M : TraceModel T s U) : ∃ l, traceCoord l ∈ U :=
  T.coords.trace_in T.σ T.marked T.other s U M.eval T.uniformizer_mem T.uniformizer_ne
    T.odd M.simple T.involution T.preservesUnit T.preservesSign M.scalarSquare T.markedSquare

def bit (M : TraceModel T s U) : Bool := Classical.choose M.exists_trace

theorem mem (M : TraceModel T s U) : traceCoord M.bit ∈ U := Classical.choose_spec M.exists_trace

omit [IsDomain R] in
theorem rescale {V : Subgroup SplitCoord} {t : R} (M : TraceModel T s U)
    (new : T.coords.SplitEvaluation T.σ T.marked T.other (s*t^2) V)
    (ht : residueUnit I t) : TraceModel T (s*t^2) V := by
  have hts : residueUnit I (t^2) := by simpa only [pow_two] using OddCoordinates.unit_mul ht ht
  have hs := (OddCoordinates.factor_unit (OddCoordinates.factor_unit
    (OddCoordinates.factor_unit M.simple).1).1).1
  refine ⟨new,?_,?_⟩
  · rw [show s*t^2*T.marked*(T.marked-T.σ T.marked)*(OddCoordinates.otherQuad T.σ T.other).eval T.marked =
      (s*T.marked*(T.marked-T.σ T.marked)*(OddCoordinates.otherQuad T.σ T.other).eval T.marked)*t^2 by ring]
    exact OddCoordinates.unit_mul M.simple hts
  · rw [T.coords.mul _ _ hs hts,M.scalarSquare,one_mul,pow_two,T.coords.mul _ _ ht ht,sign_sq]

theorem diagonal_stable {V : Subgroup SplitCoord} {t : R} (M : TraceModel T s U)
    (Vmodel : TraceModel T (s*t^2) V)
    (ht : residueUnit I t) (hmarked : residueUnit I (-s*T.marked))
    (hother : residueUnit I (-s*T.other)) (boundU : Nat.card U ≤ 4) (boundV : Nat.card V ≤ 4)
    (branchU : branchCoord ∈ U) (branchV : branchCoord ∈ V) : M.bit = Vmodel.bit :=
  T.coords.diagonal_stable T.σ T.marked T.other s ht U V M.eval Vmodel.eval
    T.uniformizer_mem T.uniformizer_ne T.odd M.simple hmarked hother T.involution T.preservesUnit
    T.preservesSign M.scalarSquare T.markedSquare boundU boundV branchU branchV M.mem Vmodel.mem

theorem rational_diagonal_stable [IsLocalRing R] {V : Subgroup SplitCoord} {p : ℕ} [Fact p.Prime]
    (M : TraceModel T s U) (oddP : Odd p) (inc : ℤ_[p] →+* R) (res : ZMod p →+* R ⧸ I)
    (residueDegree : Nat.card (R ⧸ I) = p^2)
    (compat : (Ideal.Quotient.mk I).comp inc = res.comp PadicInt.toZMod)
    (u : ℤ_[p]ˣ) (Vmodel : TraceModel T (s*inc u.val) V)
    (hmarked : residueUnit I (-s*T.marked)) (hother : residueUnit I (-s*T.other))
    (boundU : Nat.card U ≤ 4) (boundV : Nat.card V ≤ 4) (branchU : branchCoord ∈ U)
    (branchV : branchCoord ∈ V) (generatorBit : Bool) :
    (generatorBit ^^ M.bit) = (generatorBit ^^ Vmodel.bit) :=
  T.coords.rational_twist_diagonal oddP inc res residueDegree compat T.σ T.marked T.other s u
    U V M.eval Vmodel.eval T.uniformizer_mem T.uniformizer_ne T.odd M.simple hmarked hother
    T.involution T.preservesUnit T.preservesSign M.scalarSquare T.markedSquare boundU boundV branchU branchV
    M.mem Vmodel.mem generatorBit

end TraceModel
end Model

/-- A slot of a batch, with the local arithmetic carried together with
the point-evaluation rule for its actual Kummer image. -/
structure TraceInput (U : Subgroup SplitCoord) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  I : Ideal R
  [maximal : I.IsMaximal]
  [henselian : HenselianRing R I]
  frame : TraceFrame I
  scalar : R
  model : TraceModel frame scalar U

attribute [instance] TraceInput.ring TraceInput.domain TraceInput.maximal TraceInput.henselian

namespace TraceInput
variable {U : Subgroup SplitCoord} (T : TraceInput U)

def bit : Bool := T.model.bit
theorem mem : traceCoord T.bit ∈ U := T.model.mem

theorem diagonal_stable {V : Subgroup SplitCoord} {t : T.R}
    (new : TraceModel T.frame (T.scalar*t^2) V) (ht : residueUnit T.I t)
    (hm : residueUnit T.I (-T.scalar*T.frame.marked))
    (hc : residueUnit T.I (-T.scalar*T.frame.other))
    (boundU : Nat.card U ≤ 4) (boundV : Nat.card V ≤ 4)
    (branchU : branchCoord ∈ U) (branchV : branchCoord ∈ V) : T.bit = new.bit :=
  T.model.diagonal_stable new ht hm hc boundU boundV branchU branchV

end TraceInput

section Chart
open Seven.Descent Seven.Descent.Global

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
  {L : PlaceQ → Type*} [∀ l, AddCommGroup (L l)] {loc : ∀ l, G →+ L l} {δ : H →+ G}
  {ps : List ℕ} {n : ℕ} {v : Index n → ℕ} {g : Index n → O .B} {d : ℤ}
  {A : UniformDescent (ps := ps) .B d v (fun _ => SplitCoord) loc δ}
  {s : ∀ i, Split (v i) (g i)}

theorem BChart.trace_bit (C : BChart A s) (i : Index n) (T : TraceInput (A.newImage i)) :
    C.l i = T.bit := trace_bit_unique _ _ _ (C.bound i) (C.branch i) (C.trace i) T.mem

theorem BChart.trace_diagonal (C : BChart A s) (i : Index n) (T : TraceInput (A.newImage i)) :
    C.diag A s i = (readBit ((C.coords i).unit false (image (g i))) ^^ T.bit) := by
  rw [BChart.diag,C.trace_bit i T]

end Chart

section ActualCompletion
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField IsLocalRing

local instance {a : Side} (v : Place a) : (completionIdeal v).IsMaximal := completionIdeal_maximal v
local instance {a : Side} (v : Place a) : IsAdicComplete (completionIdeal v) v.Ring :=
  AdicCompletion.isAdicComplete_self (ideal v.g) (ideal v.g).fg_of_isNoetherianRing
local instance {a : Side} (v : Place a) : IsLocalRing v.Ring :=
  isLocalRing_of_isAdicComplete_maximal (completionIdeal v)

lemma completion_aut_mem {a : Side} (v : Place a) (σ : v.Ring ≃+* v.Ring) (x : v.Ring) :
    σ x ∈ completionIdeal v ↔ x ∈ completionIdeal v := by
  rw [IsLocalRing.eq_maximalIdeal (completionIdeal_maximal v)]
  change (¬IsUnit (σ x)) ↔ (¬IsUnit x)
  exact not_congr (isUnit_map_iff σ x)

def completionResidueMap {a : Side} (v : Place a) (σ : v.Ring ≃+* v.Ring) :
    (v.Ring ⧸ completionIdeal v) →+* (v.Ring ⧸ completionIdeal v) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (completionIdeal v)).comp σ.toRingHom)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((completion_aut_mem v σ x).mpr hx))

lemma completion_aut_square {a : Side} (v : Place a) (σ : v.Ring ≃+* v.Ring) (x : v.Ring) :
    IsSquare (reductionMap v (σ x)) ↔ IsSquare (reductionMap v x) := by
  let e := completionResidueEquiv v
  have apply_e (y : v.Ring) : e (Ideal.Quotient.mk (completionIdeal v) y) = reductionMap v y := by
    simp [e,completionResidueEquiv,RingHom.quotientKerEquivOfSurjective_apply_mk]
  have fwd (τ : v.Ring ≃+* v.Ring) (y : v.Ring)
      (h : IsSquare (reductionMap v y)) : IsSquare (reductionMap v (τ y)) := by
    rw [← apply_e] at h ⊢
    have q := h.map e.symm
    rw [RingEquiv.symm_apply_apply] at q
    exact (q.map (completionResidueMap v τ)).map e
  exact ⟨fun h => by simpa only [RingEquiv.symm_apply_apply] using fwd σ.symm (σ x) h, fwd σ x⟩

variable {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p)

theorem markedTraceUniformizer : Irreducible (intoRing (markedCompletionPlace F hp) (p:O .B)) :=
  localUniformizer (markedCompletionPlace F hp) p _ (F.family.split p hp).eqn (F.family.split p hp).diff

lemma markedTraceOdd : (2 : (markedCompletionPlace F hp).Ring) ∉ completionIdeal (markedCompletionPlace F hp) := by
  let v := markedCompletionPlace F hp
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  let _ := Ideal.Quotient.field (completionIdeal v)
  let e := scalarResidue v p (F.family.split p hp).left_dvd
  intro h
  have eq := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_ofNat] at eq
  have z : (2:ZMod p) = 0 := e.injective (by rw [map_ofNat,map_zero,eq])
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by have := F.family.prime_large hp; omega))
    ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp z)

open Classical in
/-- Fix the actual marked completion, its rational uniformizer and
its marked root. The second root is transported from the other factor
by the chosen identification of the two quadratic completions. -/
def markedTraceFrame (σ : (markedCompletionPlace F hp).Ring ≃+* (markedCompletionPlace F hp).Ring)
    (inv : ∀ x, σ (σ x) = x) (other : (markedCompletionPlace F hp).Ring) :
    TraceFrame (completionIdeal (markedCompletionPlace F hp)) where
  π := intoRing (markedCompletionPlace F hp) (p:O .B)
  coords := completionOddCoordinates _ (markedTraceUniformizer F hp)
  σ := σ
  marked := intoRing (markedCompletionPlace F hp) thetaB
  other := other
  uniformizer_mem := by
    let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
    simpa only [map_natCast] using completion_prime_mem (markedCompletionPlace F hp) p (F.family.split p hp).left_dvd
  uniformizer_ne := (markedTraceUniformizer F hp).ne_zero
  odd := markedTraceOdd F hp
  involution := inv
  preservesUnit x hx := fun ez => hx (Ideal.Quotient.eq_zero_iff_mem.mpr
    ((completion_aut_mem _ σ x).mp (Ideal.Quotient.eq_zero_iff_mem.mp ez)))
  preservesSign x := congrArg tok (decide_eq_decide.mpr (not_congr (completion_aut_square _ σ x)))
  markedSquare := by
    change tok (decide (¬ IsSquare (reductionMap (markedCompletionPlace F hp)
      (intoRing (markedCompletionPlace F hp) thetaB)))) = 1
    rw [reductionMap_eval,← tok_false,tok_inj.eq_iff,decide_eq_false_iff_not,not_not]
    exact (F.family.arithmetic p hp).2.2.2

section Scalar
variable [Fact p.Prime]
local notation "V" => markedCompletionPlace F hp

def markedScalar (s : ℤ_[p]ˣ) : (V).Ring :=
  scalarIntegers V p (F.family.split p hp).left_dvd s.val

theorem markedTraceSeparable (σ : (V).Ring ≃+* (V).Ring) (inv : ∀ x, σ (σ x) = x)
    (other : (V).Ring)
    (factor : (markedTraceFrame F hp σ inv other).polynomial = monicQuintic .B (1:(V).Ring)) :
    ((markedTraceFrame F hp σ inv other).polynomial.map (Ideal.Quotient.mk (completionIdeal V))).Separable := by
  let e := scalarResidue V p (F.family.split p hp).left_dvd
  let _ := Ideal.Quotient.field (completionIdeal V)
  have prime := F.family.D.prime _ hp
  have large := F.family.prime_large hp
  have no : ¬p ∣ 2*3*11*71*(1:ℤ).natAbs := by
    change ¬p ∣ 2*3*11*71
    simp only [prime.dvd_mul,not_or]
    exact ⟨⟨⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
  have sep := ((monic_good .B 1 prime no).2).map (f := e)
  rw [monic_quintic_map,Int.cast_one,map_one] at sep
  rw [factor,monic_quintic_map,map_one]
  exact sep

theorem markedTraceModel (σ : (V).Ring ≃+* (V).Ring) (inv : ∀ x, σ (σ x) = x)
    (other : (V).Ring) (u : ℤ_[p]ˣ) {U : Subgroup SplitCoord}
    (factor : (markedTraceFrame F hp σ inv other).polynomial = monicQuintic .B (1:(V).Ring))
    (eval : let T := markedTraceFrame F hp σ inv other
      T.coords.SplitEvaluation σ T.marked other (markedScalar F hp u) U) :
    TraceModel (markedTraceFrame F hp σ inv other) (markedScalar F hp u) U := by
  classical
  refine TraceModel.ofSeparable eval ?_ (markedTraceSeparable F hp σ inv other factor) ?_
  · exact (u.isUnit.map ((Ideal.Quotient.mk (completionIdeal V)).comp
      (scalarIntegers V p (F.family.split p hp).left_dvd))).ne_zero
  · obtain ⟨w,_,eq⟩ := marked_completion_unit_square F hp u
    have he : markedScalar F hp u = w^2 := eq
    change tok (decide (¬ IsSquare (reductionMap V (markedScalar F hp u)))) = 1
    rw [he,map_pow,← tok_false,tok_inj.eq_iff,decide_eq_false_iff_not,not_not]
    exact ⟨reductionMap V w,sq _⟩

def markedTraceInput (σ : (V).Ring ≃+* (V).Ring) (inv : ∀ x, σ (σ x) = x)
    (other : (V).Ring) (u : ℤ_[p]ˣ) {U : Subgroup SplitCoord}
    (factor : (markedTraceFrame F hp σ inv other).polynomial = monicQuintic .B (1:(V).Ring))
    (eval : let T := markedTraceFrame F hp σ inv other
      T.coords.SplitEvaluation σ T.marked other (markedScalar F hp u) U) : TraceInput U where
  R := (V).Ring
  I := completionIdeal V
  frame := markedTraceFrame F hp σ inv other
  scalar := markedScalar F hp u
  model := markedTraceModel F hp σ inv other u factor eval

theorem markedTraceTransport {σ : (V).Ring ≃+* (V).Ring} {inv : ∀ x, σ (σ x) = x}
    {other : (V).Ring} {u w : ℤ_[p]ˣ} {U W : Subgroup SplitCoord}
    (M : TraceModel (markedTraceFrame F hp σ inv other) (markedScalar F hp u) U)
    (N : TraceModel (markedTraceFrame F hp σ inv other) (markedScalar F hp w) W)
    (hm : residueUnit (completionIdeal V) (-markedScalar F hp u*(markedTraceFrame F hp σ inv other).marked))
    (hc : residueUnit (completionIdeal V) (-markedScalar F hp u*other))
    (boundU : Nat.card U ≤ 4) (boundW : Nat.card W ≤ 4)
    (branchU : branchCoord ∈ U) (branchW : branchCoord ∈ W) : M.bit = N.bit := by
  let ratio : ℤ_[p]ˣ := u⁻¹*w
  have cancel : u*ratio = w := by simp [ratio,← mul_assoc]
  have e : markedScalar F hp (u*ratio) = markedScalar F hp w := congrArg (markedScalar F hp) cancel
  change scalarIntegers V p (F.family.split p hp).left_dvd (u.val*ratio.val) = _ at e
  rw [map_mul] at e
  obtain ⟨t,ht,et⟩ := marked_completion_unit_square F hp ratio
  have et' : markedScalar F hp ratio = t^2 := et
  change markedScalar F hp u * markedScalar F hp ratio = _ at e
  rw [et'] at e
  have compare (s : (V).Ring) (eq : s = markedScalar F hp u*t^2)
      (N' : TraceModel (markedTraceFrame F hp σ inv other) s W) : M.bit = N'.bit := by
    subst s
    exact M.diagonal_stable N' ht hm hc boundU boundW branchU branchW
  exact compare _ e.symm N

end Scalar

end ActualCompletion

#print axioms TraceInput.mem
#print axioms TraceInput.diagonal_stable
#print axioms TraceModel.rational_diagonal_stable
#print axioms BChart.trace_diagonal
#print axioms markedTraceFrame
#print axioms markedTraceModel
#print axioms markedTraceInput
#print axioms markedTraceTransport
end
end Seven.Tower.Uniform
