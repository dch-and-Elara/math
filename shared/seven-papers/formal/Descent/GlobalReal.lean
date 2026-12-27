import Descent.GlobalOddRows

namespace Seven.Descent.Global

open NumberField NumberField.InfinitePlace Seven.Mumford Polynomial
noncomputable section

def rootBasis (a : Side) : PowerBasis ℚ (K a) :=
  PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ (root a)) (generates a)

theorem rootBasis_gen (a : Side) : (rootBasis a).gen = root a :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

theorem root_minpoly (a : Side) : minpoly ℚ (root a) = polynomial a.rootPolynomial := by
  have hd : (minpoly ℚ (root a)).natDegree = 4 := by
    have h := (rootBasis a).finrank
    rw [rootBasis,PowerBasis.ofAdjoinSimpleEqTop_dim,degree] at h
    exact h.symm
  have shape (u v w t : ℚ) : polynomial [u,v,w,t,1] =
      X^4 + (C t * X^3 + C w * X^2 + C v * X + C u) := by
    simp [polynomial,QPoly.eval,Polynomial.algebraMap_eq]
    ring
  have hm (u v w t : ℚ) : (polynomial [u,v,w,t,1]).Monic ∧
      (polynomial [u,v,w,t,1]).natDegree ≤ 4 := by
    rw [shape]
    exact ⟨monic_X_pow_add (by compute_degree!), by compute_degree!⟩
  have hf (a : Side) : (polynomial a.rootPolynomial).Monic ∧
      (polynomial a.rootPolynomial).natDegree ≤ 4 := by
    cases a
    · exact hm 1 4 (-3) (-2)
    · exact hm (-3) (-6) 7 (-2)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ (root a)))
    (hf a).1 (minpoly.dvd ℚ (root a) (by rw [aeval_polynomial]; exact root_eq a))
    (hd ▸ (hf a).2)).symm

def realEmbedding {a : Side} {x : ℝ} (h : QPoly.eval x a.rootPolynomial = 0) :
    K a →+* ℝ :=
  ((rootBasis a).lift x (by rw [rootBasis_gen,root_minpoly,aeval_polynomial]; exact h)).toRingHom

theorem realEmbedding_root {a : Side} {x : ℝ} (h : QPoly.eval x a.rootPolynomial = 0) :
    realEmbedding h (root a) = x := by
  rw [← rootBasis_gen a]
  exact (rootBasis a).lift_gen _ _

theorem real_card_le (a : Side) : Nat.card (K a →+* ℝ) ≤ a.boxes.length := by
  classical
  let C := {φ : K a →+* ℂ // ComplexEmbedding.IsReal φ}
  let f : (K a →+* ℝ) → C := fun φ => ⟨Complex.ofRealHom.comp φ,by
    rw [ComplexEmbedding.isReal_iff]
    ext1 x
    simp [RingHom.comp_apply]⟩
  have hinj : Function.Injective f := by
    intro u v h
    ext1 x
    exact Complex.ofReal_injective (congrArg (fun g : C => g.val x) h)
  have h := Nat.card_le_card_of_injective f hinj
  have he : Nat.card C = nrRealPlaces (K a) := by
    change Nat.card {φ : K a →+* ℂ // ComplexEmbedding.IsReal φ} = _
    rw [Nat.card_eq_fintype_card]
    exact card_real_embeddings _
  rw [he] at h
  have hs := signature_sum a
  cases a
  · change _ ≤ 4
    omega
  · change _ ≤ 2
    have := complex_B
    omega

theorem boxes_order (a : Side) (i j : Fin a.boxes.length) (h : i < j) :
    (a.boxes[i]).hi < (a.boxes[j]).lo := by
  cases a <;> revert i j <;> decide +kernel

def realSlots {a : Side} {xs : List ℝ} (h : RealFrame a xs) :
    Fin xs.length ≃ (K a →+* ℝ) := by
  let ib (i : Fin xs.length) : Fin a.boxes.length := (finCongr h.length_eq.symm) i
  let f (i : Fin xs.length) : K a →+* ℝ :=
    realEmbedding (h.get (ib i).isLt i.isLt).2
  have hroot (i : Fin xs.length) : f i (root a) = xs[i] := realEmbedding_root _
  have hinj : Function.Injective f := by
    suffices ht : ∀ i j : Fin xs.length, i < j → f i ≠ f j by
      intro i j he
      exact (lt_trichotomy i j).resolve_left (fun h => ht i j h he) |>.resolve_right
        (fun h => ht j i h he.symm)
    intro i j hij he
    have hs := hroot i
    rw [he,hroot j] at hs
    have hi := (h.get (ib i).isLt i.isLt).1
    have hj := (h.get (ib j).isLt j.isLt).1
    have hb : ((a.boxes[ib i]).hi : ℝ) < (a.boxes[ib j]).lo := by
      exact_mod_cast boxes_order a (ib i) (ib j) hij
    exact (ne_of_lt (hi.2.trans_lt (hb.trans_le hj.1))) hs.symm
  exact Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hinj,(Nat.card_le_card_of_injective f hinj).antisymm
      (by rw [Nat.card_fin,← h.length_eq]; exact real_card_le a)⟩)

theorem realSlots_root {a : Side} {xs : List ℝ} (h : RealFrame a xs) (i : Fin xs.length) :
    realSlots h i (root a) = xs[i] :=
  realEmbedding_root (h.get ((finCongr h.length_eq.symm) i).isLt i.isLt).2

theorem map_eval {a : Side} (φ : K a →+* ℝ) (q : QPoly) :
    φ (QPoly.eval (root a) q) = QPoly.eval (φ (root a)) q := by
  induction q with
  | nil => simp [QPoly.eval]
  | cons x q ih => simp [QPoly.eval,ih]

def signClass (b : Bool) : Sq ℝ := if b then cl (-1 : ℝ) else 1

theorem signClass_inj : Function.Injective signClass := by
  have h : cl (-1 : ℝ) ≠ 1 := by rw [ne_eq,cl_eq,Real.isSquare_iff]; norm_num
  intro b c he
  cases b <;> cases c <;> simp_all [signClass]

theorem signClass_xor (b c : Bool) : signClass (b ^^ c) = signClass b * signClass c := by
  cases b <;> cases c <;> simp [signClass,sq_id]

theorem signClass_value (x : ℝ) : cl x = signClass (decide (x < 0)) := by
  by_cases h : x < 0
  · simp only [signClass, h, decide_true, ite_true]
    rw [← sq_eq,← cl_mul (ne_of_lt h) (by norm_num),cl_eq,Real.isSquare_iff]
    linarith
  · simpa [signClass,h] using (cl_eq x).mpr (Real.isSquare_iff.mpr (le_of_not_gt h))

theorem mask_bound (xs : List Bool) : mask xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [mask,List.length_cons,pow_succ,Nat.bit]
    cases b <;> simp at * <;> omega

theorem mask_bit (xs : List Bool) (i : Fin xs.length) : (mask xs).testBit i = xs[i] := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons b xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · change (Nat.bit b (mask xs)).testBit (j.val+1) = xs[j]
      rw [Nat.testBit_add_one]
      simpa [Nat.bit_div_two] using ih j

def realDecode {a : Side} {xs : List ℝ} (h : RealFrame a xs) (n : ℕ) : Fibre a 0 :=
  fun φ : K a →+* ℝ => signClass (n.testBit ((realSlots h).symm φ))

theorem real_decode_inj {a : Side} {xs : List ℝ} (h : RealFrame a xs) :
    Set.InjOn (realDecode h) {n | n < 2^xs.length} := by
  intro m hm n hn he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < xs.length
  · let j : Fin xs.length := ⟨i,hi⟩
    have hb := congrFun he (realSlots h j)
    change signClass (m.testBit ((realSlots h).symm (realSlots h j))) =
      signClass (n.testBit ((realSlots h).symm (realSlots h j))) at hb
    simpa [j] using signClass_inj hb
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hb),Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hb)]

theorem real_value {a : Side} {xs : List ℝ} (h : RealFrame a xs) (q : QPoly) :
    atPlace a 0 q = realDecode h (signMask xs q) := by
  funext φ
  let i := (realSlots h).symm φ
  have he : φ (root a) = xs[i] := by
    rw [← realSlots_root h i,(realSlots h).apply_symm_apply]
  change sqMap φ (cl (QPoly.eval (root a) q)) = signClass ((signMask xs q).testBit i)
  rw [sqMap_cl,map_eval,he,signClass_value,signMask]
  let j : Fin (xs.map fun x => decide (QPoly.eval x q < 0)).length := ⟨i,by simp⟩
  simpa [j] using congrArg signClass (mask_bit _ j).symm

theorem real_values {a : Side} {xs : List ℝ} (h : RealFrame a xs) (qs : List QPoly) :
    (∀ n ∈ qs.map (signMask xs), n < 2^xs.length) ∧
      qs.map (atPlace a 0) = (qs.map (signMask xs)).map (realDecode h) := by
  constructor
  · intro n hn
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hn
    simpa [signMask] using mask_bound (xs.map fun x => decide (QPoly.eval x q < 0))
  · rw [List.map_map]
    exact List.map_congr_left (fun q _ => real_value h q)

theorem real_realized {r : Run} (hr : r ∈ Archive.allRuns) :
    Nonempty (Realized r r.realRow) := by
  obtain ⟨xs,h,hp⟩ := archived_real_rows_sound hr
  have h0 : r.realRow.place = 0 := by
    have he := (valid_run hr).2.2.1
    cases hl : r.localRows with
    | nil => simp [hl] at he
    | cons row rows =>
      simp only [hl,List.map_cons,List.cons.injEq] at he
      simpa [Run.realRow,hl] using he.1
  apply Coordinates.realized hp
  rw [h0]
  have hz : realDecode h 0 = 1 := by
    funext φ
    change signClass (Nat.testBit 0 _) = (1 : Sq ℝ)
    simp [signClass]
  have ha (m n : ℕ) : realDecode h (m ^^^ n) = realDecode h m * realDecode h n := by
    funext φ
    change signClass ((m ^^^ n).testBit _) = signClass (m.testBit _) * signClass (n.testBit _)
    rw [Nat.testBit_xor,signClass_xor]
  simpa only [List.map_map,Function.comp_def] using
    coordinates_of_bound hz ha (real_decode_inj h)
      (real_values h (r.realRow.witnesses.map (Witness.representativeCoeffs r.twist r.side.theta)))
      (real_values h r.generators)

theorem real_rows {r : Run} (hr : r ∈ Archive.allRuns) {row : LocalRow}
    (hw : row ∈ r.localRows) (hp : row.place = 0) : Nonempty (Realized r row) := by
  have h : (r,row) ∈ rowsAt (· == 0) := List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr
    ⟨row,List.mem_filter.mpr ⟨hw,by simp [hp]⟩,rfl⟩⟩
  rw [real_coverage] at h
  obtain ⟨t,ht,he⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact real_realized ht

#print axioms real_rows

end
end Seven.Descent.Global
