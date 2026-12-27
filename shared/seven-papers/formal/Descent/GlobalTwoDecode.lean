import Descent.GlobalTwoChecks
import Descent.GlobalOddMasks

namespace Seven.Descent.Global.Dya

open NumberField Seven.Mumford
noncomputable section

variable {a : Side}

theorem runBits_zero {M : Type*} [CommMonoid M] (xs : List M) : runBits xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [runBits, ih]

theorem runBits_xor {L : Type*} [Field L] (xs : List (Sq L)) (m n : ℕ) :
    runBits xs (m ^^^ n) = runBits xs m * runBits xs n := by
  induction xs generalizing m n with
  | nil => simp [runBits]
  | cons x xs ih =>
    have hd : (m ^^^ n) / 2 = m/2 ^^^ n/2 := by
      simpa [Nat.shiftRight_eq_div_pow] using quotient_xor 1 m n
    have hb (y : ℕ) : (y%2 = 1) = (y.testBit 0 = true) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_zero, Nat.div_one]
    simp only [runBits, hd, ih, hb, Nat.testBit_xor]
    rw [mul_mul_mul_comm]
    cases m.testBit 0 <;> cases n.testBit 0 <;> simp [sq_id]

theorem basis_mem_unit (a : Side) (x : O a) (h : x ∈ basisU a) : x ∉ ideal (pi a) := by
  apply unit_sound
  have hu (a : Side) : (basisU a).all (unitTest a) = true := by
    cases a <;> decide +kernel
  exact List.all_eq_true.mp (hu a) x h

theorem unit_mem (a : Side) (n : ℕ) : unit a n ∉ ideal (pi a) := by
  suffices h : ∀ xs : List (O a), (∀ x ∈ xs, x ∉ ideal (pi a)) →
      ∀ n, runBits xs n ∉ ideal (pi a) from h _ (basis_mem_unit a) n
  let hp := (maximal (pi_prime a).1).isPrime
  intro xs
  induction xs with
  | nil => intro _ _; exact hp.one_notMem
  | cons x xs ih =>
    intro h n
    rw [runBits]
    refine fun hm => (hp.mem_or_mem hm).elim ?_ (ih (fun u hu => h u (by simp [hu])) _)
    split
    · exact h x (by simp)
    · exact hp.one_notMem

theorem nonzero_of_unit {x : O a} (h : x ∉ ideal (pi a)) : x ≠ 0 :=
  fun he => h (he ▸ Ideal.zero_mem _)

theorem runBits_local (v : Place a) (xs : List (O a)) (n : ℕ)
    (h : ∀ x ∈ xs, x ≠ 0) :
    cl (v.embed (runBits xs n : O a)) =
      runBits (xs.map fun x : O a => cl (v.embed (x : K a))) n := by
  have hn (ys : List (O a)) (hys : ∀ x ∈ ys, x ≠ 0) (n : ℕ) : runBits ys n ≠ 0 := by
    induction ys generalizing n with
    | nil => exact one_ne_zero
    | cons y ys ih =>
      rw [runBits]
      apply mul_ne_zero _ (ih (fun x hx => hys x (by simp [hx])) _)
      split
      · exact hys _ (by simp)
      · exact one_ne_zero
  induction xs generalizing n with
  | nil => simp [runBits, cl_one]
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, y ≠ 0 := fun y hy => h y (by simp [hy])
    by_cases hb : n%2 = 1
    · simp only [runBits, List.map_cons, hb, ite_true]
      change cl (v.embed ((x : K a) * (runBits xs (n/2) : O a))) = _
      rw [map_mul, cl_mul (nz_int (h x (by simp))) (nz_int (hn xs ht _)), ih _ ht]
    · simpa only [runBits, List.map_cons, hb, ite_false, one_mul] using ih (n/2) ht

def uniformPlace (a : Side) : Above a 2 :=
  ⟨⟨pi a,(pi_prime a).1⟩,by simp [above_two]⟩

theorem above_eq (v : Above a 2) : v.val.g = pi a := by
  simpa [above_two] using v.property

def decode (a : Side) (n : ℕ) : Fibre a 2 := fun v : Above a 2 =>
  runBits ((pi a :: basisU a).map fun x : O a => cl (v.val.embed (x : K a))) n

theorem decode_zero (a : Side) : decode a 0 = 1 := by
  funext v
  exact runBits_zero _

theorem decode_add (a : Side) (m n : ℕ) : decode a (m ^^^ n) = decode a m * decode a n := by
  funext v
  exact runBits_xor _ _ _

theorem decode_at (v : Above a 2) (n : ℕ) :
    decode a n v =
      (if n%2 = 1 then cl (v.val.embed (pi a : K a)) else 1) *
        cl (v.val.embed (unit a (n/2) : O a)) := by
  unfold unit
  change _ * _ = _ * _
  rw [runBits_local v.val (basisU a) _ (fun x h => nonzero_of_unit (basis_mem_unit a x h))]

theorem decode_kernel {n : ℕ} (hn : n < 64) (h : decode a n = 1) : n = 0 := by
  let v := uniformPlace a
  have he := congrFun h v
  change decode a n v = (1 : Sq v.val.L) at he
  rw [decode_at] at he
  by_cases hb : n%2 = 1
  · rw [ite_eq_left hb, ← cl_mul (nz_int (pi_prime a).1.ne_zero)
      (nz_int (nonzero_of_unit (unit_mem a _))), ← map_mul, cl_eq] at he
    change IsSquare (v.val.embed ((↑(pi a * unit a (n/2)) : K a))) at he
    rw [v.val.square_int, above_eq v] at he
    exact (Once.not_square (pi_prime a).1.ne_zero (maximal (pi_prime a).1).isPrime
      ⟨_,rfl,unit_mem a _⟩ he).elim
  · rw [ite_eq_right hb,one_mul,cl_eq,v.val.square_int,above_eq v] at he
    have ht := List.all_eq_true.mp (testU_all a) (n/2) (List.mem_range.mpr (by omega))
    obtain ⟨hu,hc⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨hc,hh⟩ := of_decide_eq_true hc
    have hu' : val a (coords (unit a (n/2) : K a)) = unit a (n/2) := RingOfIntegers.ext hc
    rw [← hu'] at he
    have := hh.resolve_right (by simpa using square_code he)
    omega

theorem decode_inj (a : Side) : Set.InjOn (decode a) {n | n < 2^6} := by
  intro m hm n hn he
  have h : m ^^^ n = 0 := by
    apply decode_kernel (Nat.xor_lt_two_pow (n := 6) hm hn)
    rw [decode_add,he]
    funext v
    exact sq_id _
  exact (xor_injective m (h.trans (Nat.xor_self m).symm)).symm

theorem getMask_sound {f : DyadicPlace} {q : QPoly} {c : DyadicValue} {m : ℕ}
    (h : c.getMask f q = some m) :
    c.identityCheck f.side q = true ∧ m = c.exponent%2 + 2*c.unitBits := by
  unfold DyadicValue.getMask at h
  cases hi : c.identityCheck f.side q
  · simp [hi] at h
  refine ⟨rfl,?_⟩
  cases hu : modEight c.unitCoeffs with
  | none => simp [hi,hu] at h
  | some u =>
    cases hz : dyadicResidueUnit u
    · simp [hi,hu,hz] at h
    cases hv : (unitProducts f.side.dyadicModel f.unitBasis)[c.unitBits]? with
    | none => simp [hi,hu,hv] at h
    | some v =>
      by_cases hs : IPoly.mulRed 8 f.side.dyadicModel u v ∈ f.squares
      · exact (show c.exponent%2 + 2*c.unitBits = m by simpa [hi,hu,hz,hv,hs] using h).symm
      · simp [hi,hu,hz,hv,hs] at h

theorem value_sound {f : DyadicPlace} {q : QPoly} {c : DyadicValue} {m : ℕ}
    (h : c.getMask f q = some m) (hc : checkV f.side c = true) :
    m < 2^6 ∧ atPlace f.side 2 q = decode f.side m := by
  obtain ⟨hi,hm⟩ := getMask_sound h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hlt,he,hs⟩ := of_decide_eq_true hv
  refine ⟨by omega,?_⟩
  funext v
  change sqMap v.val.embed (cl (QPoly.eval (root f.side) q)) = decode f.side m v
  rw [sqMap_cl,decode_at,hm,show (c.exponent%2 + 2*c.unitBits)%2 = c.exponent%2 by omega,
    show (c.exponent%2 + 2*c.unitBits)/2 = c.unitBits by omega]
  let u := unit f.side c.unitBits
  let b := val f.side (coords (y f.side c * (u : K f.side)))
  have hloc : LocalSquare (ideal (pi f.side)) b := of_square_code (unit_sound hu) hs
  have hb := nz_int (v := v.val) (nonzero_of_unit (unit_sound hu))
  have he' : v.val.embed (b : K f.side) = v.val.embed (y f.side c) * v.val.embed (u : K f.side) := by
    exact (congrArg v.val.embed he).trans (map_mul _ _ _)
  rw [he'] at hb
  have hsq := (v.val.square_int b).mpr (by rw [above_eq v]; exact hloc)
  rw [he',← cl_eq,cl_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb),sq_eq] at hsq
  have hp := nz_int (v := v.val) (pi_prime f.side).1.ne_zero
  rw [c.identity_sound (root_eq f.side) hi,pi_eval,t_eval,← y,map_mul,map_pow,
    cl_mul (pow_ne_zero _ hp) (left_ne_zero_of_mul hb),cl_pow hp,hsq]

theorem masks_sound {f : DyadicPlace} {qs : List QPoly} {cs : List DyadicValue} {ms : List ℕ}
    (h : allMasks f qs cs = some ms) (hc : cs.all (checkV f.side) = true) :
    (∀ n ∈ ms, n < 2^6) ∧ qs.map (atPlace f.side 2) = ms.map (decode f.side) := by
  induction qs generalizing cs ms with
  | nil =>
    cases cs <;> simp [allMasks] at h
    subst ms
    simp
  | cons q qs ih =>
    cases cs with
    | nil => simp [allMasks] at h
    | cons c cs =>
      cases hq : c.getMask f q with
      | none => simp [allMasks,hq] at h
      | some n =>
        cases ht : allMasks f qs cs with
        | none => simp [allMasks,hq,ht] at h
        | some ns =>
          simp [allMasks,hq,ht] at h
          subst ms
          obtain ⟨hc,hcs⟩ := Bool.and_eq_true_iff.mp hc
          obtain ⟨hn,he⟩ := value_sound hq hc
          obtain ⟨hns,hes⟩ := ih ht hcs
          exact ⟨List.forall_mem_cons.mpr ⟨hn,hns⟩,by rw [List.map_cons,List.map_cons,he,hes]⟩

end
end Seven.Descent.Global.Dya
