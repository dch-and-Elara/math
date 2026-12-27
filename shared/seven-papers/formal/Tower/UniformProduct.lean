import Tower.UniformBasis
namespace Seven.Tower.Uniform
open Seven.Tower.Primes Seven.Tower.Packets
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Seven.Descent Seven.Descent.Global
variable {a : Side} {n : ℕ}

variable {M H : Type} [CommGroup M] [CommGroup H]

lemma word_const (x : Bits n) (z : M) (hz : z*z = 1) :
    wordAt (fun _ => z) x = useBit z (full x) := by
  have he (i j : Bool) : useBit z i * useBit z j = useBit z (i ^^ j) := by
    cases i <;> cases j <;> simp [hz]
  have ht (s : Finset (Index n)) :
      (∏ i ∈ s, useBit z (x i)) = useBit z (readBit (∏ i ∈ s, tok (x i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,read_mul,read_tok,he]
  exact ht Finset.univ

lemma word_sides (x : Bits n) (z : Bool → M) (hz : ∀ c, z c*z c = 1) :
    wordAt (fun i => z i.2) x =
      useBit (z false) (total x false) * useBit (z true) (total x true) := by
  have he (c : Bool) (i j : Bool) : useBit (z c) i * useBit (z c) j = useBit (z c) (i ^^ j) := by
    cases i <;> cases j <;> simp [hz]
  have ht (c : Bool) (s : Finset (Fin n)) :
      (∏ i ∈ s, useBit (z c) (x (i,c))) = useBit (z c) (readBit (∏ i ∈ s, tok (x (i,c)))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,read_mul,read_tok,he]
  rw [wordAt,pair_prod,ht,ht]
  rfl

lemma full_const (b : Bool) : full (fun _ : Index n => b) = false := by
  rw [full_total]
  unfold total
  simp

lemma see_rat (π : Class a →* M) (v : Index n → ℕ) (x : Bits n)
    (hv : ∀ i, π (rat a (v i)) = π (rat a 797)) :
    π (wordAt (fun i => rat a (v i)) x) = useBit (π (rat a 797)) (full x) := by
  rw [map_wordAt,show (fun i => π (rat a (v i))) = fun _ => π (rat a 797) from funext hv,
    word_const _ _ (by rw [← map_mul,sq_id,map_one])]

lemma see_gamma (π : Class .B →* M) (g : Index n → O .B) (x : Bits n)
    (z : Bool → Class .B) (hg : ∀ i, π (image (g i)) = π (z i.2)) :
    π (wordAt (fun i => image (g i)) x) =
      useBit (π (z false)) (total x false) * useBit (π (z true)) (total x true) := by
  rw [map_wordAt,show (fun i => π (image (g i))) = fun i => π (z i.2) from funext hg]
  exact word_sides x (fun c => π (z c)) (fun _ => by rw [← map_mul,sq_id,map_one])

lemma word_null (π : Class a →* Sign) {f : Index n → Class a}
    (h : ∀ i, π (f i) = 1) (x : Bits n) :
    π (wordAt f x) = 1 := by
  rw [map_wordAt,wordAt]
  exact Finset.prod_eq_one fun i _ => by cases x i <;> simp [h]

lemma see_new (D : Data) (π : Class .B →* Sign) (v : Index n → ℕ) (g : Index n → O .B)
    (i : Index n) (x : Bits n)
    (hx : ∀ j, j ≠ i → π (image (g j)) = tok (D.edge (v j) (v i))) :
    π (wordAt (fun j => image (g j)) x) =
      useBit (π (image (g i))) (x i) * incoming D v i x := by
  classical
  rw [map_wordAt,wordAt,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),incoming,
      ← Finset.mul_prod_erase _ (fun j => tok _) (Finset.mem_univ i)]
  congr 1
  simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_and,tok_false,one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  have h := (Finset.mem_erase.mp hj).1
  rw [hx j h,decide_eq_true h,Bool.true_and]
  cases x j <;> simp

def bitList (n : ℕ) : Bits n ≃ {l : List Column // l.length = n} where
  toFun x := ⟨List.ofFn (cols x),List.length_ofFn⟩
  invFun l i :=
    let t := l.val.get (Fin.cast l.property.symm i.1)
    if i.2 then t.2 else t.1
  left_inv x := by
    funext i
    obtain ⟨i,b⟩ := i
    cases b <;> simp [cols]
  right_inv := by
    rintro ⟨l,rfl⟩
    apply Subtype.ext
    change List.ofFn (fun i : Fin l.length => ((l.get i).1,(l.get i).2)) = l
    simp

def bitHead (n : ℕ) : Bits (n+1) ≃ Column × (Fin n → Column) where
  toFun x := (cols x 0,cols (tail x))
  invFun z i :=
    let t : Column := Fin.cases (motive:=fun _ => Column) z.1 z.2 i.1
    if i.2 then t.2 else t.1
  left_inv x := by
    funext i
    obtain ⟨i,c⟩ := i
    cases i using Fin.cases <;> cases c <;> rfl
  right_inv _ := rfl

lemma head_full (x : Bits (n+1)) : full x =
    (((bitHead n x).1.1 ^^ (bitHead n x).1.2) ^^ Packets.extra n (bitHead n x).2) := by
  rw [full_total,total_succ,total_succ,Packets.extra,parity_fn]
  simp only [tok_xor,Finset.prod_mul_distrib,read_mul]
  change ((x (0,false) ^^ total (tail x) false) ^^ (x (0,true) ^^ total (tail x) true)) =
    ((x (0,false) ^^ x (0,true)) ^^ (total (tail x) false ^^ total (tail x) true))
  cases x (0,false) <;> cases x (0,true) <;> cases total (tail x) false <;>
    cases total (tail x) true <;> decide

#print axioms see_new
#print axioms head_full
end
end Seven.Tower.Uniform
