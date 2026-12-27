import Descent.GlobalOddChecks

namespace Seven.Descent.Global

open NumberField Seven.Mumford
noncomputable section

variable {a : Side} {p : ℕ} {f : OddFactor}

def nrep (a : Side) (f : OddFactor) : O a := IPoly.eval (z a) f.nonsquare

theorem odd_unit_product (hp : p ∈ support) (H : OddField a p f) (u : QPoly)
    (v : OddValue) (hc : v.residueCheck p f u = true) (he : extra a p f u = true) :
    LocalSquare (ideal (piOf a f)) (oddU a u * (if v.bit then nrep a f else 1)) ∧
    oddU a u ≠ 0 := by
  let I := ideal (piOf a f)
  let q := Ideal.Quotient.mk I
  have hd := ((packets a hp).all _ H.above_mem)
  let _ : I.IsMaximal := maximal hd.1
  have hz : (p : O a ⧸ I) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd.2)
  have hr : IPoly.eval (q (z a)) f.factor = 0 := by
    rw [← eval_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr H.root
  have hu := test_nonzero H.norm_dvd (Bool.and_eq_true_iff.mp he).2
  have hu' : (if v.bit then nrep a f else 1) ∉ I := by
    split
    · exact H.nunit
    · exact (maximal hd.1).isPrime.one_notMem
  refine ⟨(local_square_iff H.two (fun h => ((maximal hd.1).isPrime.mem_or_mem h).elim hu hu')).mpr ?_,
    fun h => hu (by rw [h]; exact Ideal.zero_mem _)⟩
  have ht := (of_decide_eq_true hc).2.2
  have hx := congrArg (IPoly.eval (q (z a))) ht
  rw [IPoly.eval_red _ _ _ hz,IPoly.eval_rem _ _ _ hr] at hx
  change IsSquare (q (oddU a u * (if v.bit then nrep a f else 1)))
  rw [map_mul,oddU,eval_map,clearDen]
  cases hb : v.bit
  · simp only [hb,Bool.false_eq_true,↓reduceIte,IPoly.eval_mulRed _ _ _ _ _ hz hr] at hx
    rw [hx,ite_eq_right (by decide),map_one,mul_one]
    exact ⟨_,rfl⟩
  · simp only [hb,↓reduceIte,IPoly.eval_mulRed _ _ _ _ _ hz hr] at hx
    rw [hx,ite_eq_left rfl,nrep,eval_map]
    exact ⟨IPoly.eval (q (z a)) f.nonsquare * IPoly.eval (q (z a)) v.root,by ring⟩

theorem cl_pow {L : Type*} [Field L] {x : L} (hx : x ≠ 0) (n : ℕ) :
    cl (x^n) = if n%2 = 1 then cl x else 1 := by
  have h : cl (x^n) = (cl x)^n := by
    induction n with
    | zero => simp [cl_one]
    | succ n ih => rw [pow_succ,pow_succ,cl_mul (pow_ne_zero n hx) hx,ih]
  rw [h]
  simpa only [zpow_natCast,show ((n : ℤ)%2 = 1) = (n%2=1) from propext (by omega)] using parity_pow (cl x) (n : ℤ)

theorem nz_int {v : Place a} {x : O a} (hx : x ≠ 0) : v.embed (x : K a) ≠ 0 := by
  rw [Place.embed_int]
  exact (map_ne_zero_iff _ v.inj).mpr hx

def piece {L : Type*} [Field L] (x y : Sq L) (n : ℕ) : Sq L :=
  (if n%2 = 1 then x else 1) * (if n/2%2 = 1 then y else 1)

def component (v : Place a) (f : OddFactor) :=
  piece (cl (v.embed (v.g : K a))) (cl (v.embed (nrep a f : K a)))

set_option maxHeartbeats 900000 in
theorem odd_value (hp : p ∈ support) (H : OddField a p f)
    (v : Place a) (hg : v.g = piOf a f) (q : QPoly) (t : OddValue) (m : ℕ)
    (h : t.getMask ⟨a,p,[]⟩ f q = some m) (he : checkedValue a p f q t = true) :
    cl (v.embed (QPoly.eval (root a) q)) = component v f m := by
  let e := (t.division.getD (0,q)).1
  let u := (t.division.getD (0,q)).2
  have hh : QPoly.eval (root a) q = QPoly.eval (root a) f.uniformizer ^ e *
      QPoly.eval (root a) u ∧ t.residueCheck p f u = true ∧ m = e%2 + 2*t.bit.toNat := by
    cases hd : t.division with
    | none =>
      simp [OddValue.getMask,hd] at h
      simp [e,u,hd,h.1,h.2]
    | some du =>
      obtain ⟨i,w⟩ := du
      simp [OddValue.getMask,hd] at h
      simpa [e,u,hd,h.1.2,h.2] using oddIdentity_sound (a := a) (root_eq a) h.1.1
  have he' : extra a p f u = true := he
  obtain ⟨hs,hu⟩ := odd_unit_product hp H u t hh.2.1 he'
  have hv : (if t.bit then nrep a f else 1) ≠ 0 := by
    split
    · intro h
      exact H.nunit (show nrep a f ∈ ideal (piOf a f) by rw [h]; exact Ideal.zero_mem _)
    · exact one_ne_zero
  have hsq := (v.square_int (oddU a u * (if t.bit then nrep a f else 1))).mpr
    (by rw [hg]; exact hs)
  change IsSquare (v.embed ((oddU a u : K a) * ((↑(if t.bit then nrep a f else 1)) : K a))) at hsq
  rw [map_mul,← cl_eq,cl_mul (nz_int hu) (nz_int hv),sq_eq] at hsq
  have hden := of_decide_eq_true (Bool.and_eq_true_iff.mp he').1
  have heq := congrArg v.embed hden
  rw [map_mul,map_pow] at heq
  have hne := nz_int (v := v) hu
  rw [heq] at hne
  have hu' : cl (v.embed (QPoly.eval (root a) u)) =
      cl (v.embed (↑(if t.bit then nrep a f else 1) : K a)) := by
    rw [heq,cl_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
      (cl_eq _).mpr (IsSquare.sq _),mul_one] at hsq
    exact hsq
  have hz := nz_int (v := v) v.prime.ne_zero
  rw [hh.1,← H.gen,← hg,map_mul,map_pow,cl_mul (pow_ne_zero _ hz)
    (left_ne_zero_of_mul hne),cl_pow hz,hu',component,piece,hh.2.2]
  cases ht : t.bit
  · simp only [Bool.false_eq_true,↓reduceIte,Bool.toNat_false,mul_zero,add_zero,Nat.mod_mod]
    rw [show ((↑(1 : O a)) : K a) = 1 from rfl,map_one,cl_one,
      ite_eq_right (show ¬e%2/2%2 = 1 by omega)]
  · simp only [↓reduceIte,Bool.toNat_true,mul_one]
    rw [show (e%2+2)%2 = e%2 by omega,ite_eq_left (show (e%2+2)/2%2 = 1 by omega)]

end
end Seven.Descent.Global
