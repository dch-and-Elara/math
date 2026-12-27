import Tower.UniformSupport
namespace Seven.Tower.Uniform
open Seven.Tower.Primes Seven.Tower.Packets
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Seven.Descent Seven.Descent.Global
variable {a : Side} {n : ℕ}

variable {ps : List ℕ} {v : Index n → ℕ}

def grow {T : Type} (hs : Valid ps) (batch : Batch ps v)
    (write : T → Class a) (read : Class a → T)
    (safe : ∀ t, Extended ps v (write t))
    (test : ∀ y t, read (y * write t) = t ↔ ∀ i, Unramified (v i) y) :
    Old a ps × T ≃ {c : Class a // Extended ps v c} where
  toFun z := ⟨z.1.val * write z.2, fun p hp hn h => unram_mul
    (old_extend hs _ z.1 p hp hn h) (safe _ p hp hn h)⟩
  invFun z := ⟨⟨z.val * write (read z.val),recover_old hs
    (fun p hp hn h => unram_mul (z.property p hp hn h) (safe _ p hp hn h))
    ((test _ (read z.val)).mp (by rw [mul_assoc,sq_id,mul_one]))⟩,read z.val⟩
  left_inv := by
    rintro ⟨y,t⟩
    have he := (test y.val t).mpr (fun i =>
      (good_tests hs _).mp y.property _ (batch.prime i) (batch.fresh i))
    apply Prod.ext
    · apply Subtype.ext
      change y.val * write t * write (read (y.val * write t)) = y.val
      rw [he,mul_assoc,sq_id,mul_one]
    exact he
  right_inv z := by
    apply Subtype.ext
    change z.val * write (read z.val) * write (read z.val) = z.val
    rw [mul_assoc,sq_id,mul_one]

lemma vbit_dvd {g t : O a} (hg : Prime g) (ht : Prime t) (hd : g ∣ t) (x : Class a) :
    vbit g x = vbit t x := by
  unfold vbit
  rw [multiplicity_eq_of_associated_left (hg.associated_of_dvd ht hd)]

lemma hit {g : O a} (b : Batch ps v) {i : Index n} (hg : Prime g)
    (hd : g ∣ (v i : O a)) (f : Index n → O a) (hf : ∀ j, f j ∣ (v j : O a))
    (x : Bits n) :
    vbit g (wordAt (fun j => image (f j)) x) = (x i && vbit g (image (f i))) := by
  apply word_hit x hg
  exact fun j hj => vbit_unit hg (fun h => coprime (b.prime i) (b.prime j)
    (b.inj.ne hj.symm) hg hd (h.trans (hf _)))

def jr (v : Index n → ℕ) (x : Bits n) := wordAt (fun i => rat .J (v i)) x

def jSpace (hs : Valid ps) (b : Batch ps v) (inert : ∀ i, Prime (v i : O .J)) :
    Old .J ps × Bits n ≃ {c : Class .J // Extended ps v c} :=
  grow hs b (jr v) (fun c i => vbit (v i : O .J) c)
    (extend_word (a:=.J) b (f:=fun i => v i) fun _ => dvd_refl _) (by
      intro y t
      rw [funext_iff]
      apply forall_congr'
      intro i
      have he : vbit (v i : O .J) (jr v t) = t i := by
        unfold jr rat
        rw [hit b (i:=i) (inert _) (dvd_refl _) (fun i => v i) (fun j => dvd_refl _),
          vbit_self (inert i),Bool.and_true]
      rw [vbit_mul (inert i),he,unram]
      have h (x z : Bool) : (x ^^ z) = z ↔ x = false := by cases x <;> cases z <;> decide
      rw [h]
      exact ⟨fun ht _ hg hd => (vbit_dvd hg (inert _) hd y).trans ht,
        fun ht => ht _ (inert _) (dvd_refl _)⟩)

structure Split (p : ℕ) (g : O .B) where
  mate : O .B
  eqn : (p : O .B) = g*mate
  left : Prime g
  right : Prime mate
  diff : ¬g ∣ mate

namespace Split
variable {p : ℕ} {g : O .B} (s : Split p g)
include s in
lemma left_dvd : g ∣ (p : O .B) := ⟨s.mate,s.eqn⟩
lemma right_dvd : s.mate ∣ (p : O .B) := ⟨g,s.eqn.trans (mul_comm _ _)⟩
lemma rev : ¬s.mate ∣ g := fun h => s.diff (s.right.associated_of_dvd s.left h).dvd'
lemma rat_bits : vbit g (rat .B p) = true ∧ vbit s.mate (rat .B p) = true := by
  rw [rat,s.eqn,img_mul s.left.ne_zero s.right.ne_zero,vbit_mul s.left,vbit_mul s.right,
    vbit_self s.left,vbit_self s.right,vbit_unit s.left s.diff,vbit_unit s.right s.rev]
  exact ⟨rfl,rfl⟩

lemma test (x : Class .B) :
    Unramified p x ↔ vbit g x = false ∧ vbit s.mate x = false := by
  rw [unram]
  refine ⟨fun h => ⟨h _ s.left s.left_dvd,h _ s.right s.right_dvd⟩,?_⟩
  rintro ⟨ha,hb⟩ t ht hd
  rw [s.eqn] at hd
  exact (ht.dvd_or_dvd hd).elim (fun h => (vbit_dvd ht s.left h x).trans ha)
    (fun h => (vbit_dvd ht s.right h x).trans hb)
end Split

def br (v : Index n → ℕ) (g : Index n → O .B) (e x : Bits n) :=
  wordAt (fun i => rat .B (v i)) e * wordAt (fun i => image (g i)) x

variable {g : Index n → O .B}

lemma br_bits (b : Batch ps v) (s : ∀ i, Split (v i) (g i)) (e x : Bits n) (i : Index n) :
    vbit (g i) (br v g e x) = (e i ^^ x i) ∧
    vbit (s i).mate (br v g e x) = e i := by
  have hr (t : O .B) (ht : Prime t) (hd : t ∣ (v i:O .B)) :
      vbit t (wordAt (fun j => rat .B (v j)) e) = (e i && vbit t (rat .B (v i))) :=
    hit b ht hd (fun j => v j) (fun _ => dvd_refl _) e
  rw [br,vbit_mul (s i).left,vbit_mul (s i).right,hr _ (s i).left (s i).left_dvd,
    hr _ (s i).right (s i).right_dvd,(s i).rat_bits.1,(s i).rat_bits.2,
    hit b (s i).left (s i).left_dvd g (fun j => (s j).left_dvd),
    hit b (s i).right (s i).right_dvd g (fun j => (s j).left_dvd),
    vbit_self (s i).left,vbit_unit (s i).right (s i).rev]
  simp

def bSpace (hs : Valid ps) (b : Batch ps v) (s : ∀ i, Split (v i) (g i)) :
    Old .B ps × Bits n × Bits n ≃ {c : Class .B // Extended ps v c} :=
  grow hs b (fun t : Bits n × Bits n => br v g t.1 t.2)
    (fun c => (fun i => vbit (s i).mate c,fun i => vbit (s i).mate c ^^ vbit (g i) c))
    (fun t p hp hn h => unram_mul
      (extend_word (a:=.B) b (f:=fun i => v i) (fun _ => dvd_refl _) t.1 _ hp hn h)
      (extend_word b (fun j => (s j).left_dvd) t.2 _ hp hn h)) (by
        rintro y ⟨e,x⟩
        have he (i : Index n) := br_bits b s e x i
        rw [Prod.mk.injEq,funext_iff,funext_iff,← forall_and]
        apply forall_congr'
        intro i
        change (vbit (s i).mate (y * br v g e x) = e i ∧
          (vbit (s i).mate (y * br v g e x) ^^ vbit (g i) (y * br v g e x)) = x i) ↔ _
        rw [(s i).test,vbit_mul (s i).right,vbit_mul (s i).left,(he i).1,(he i).2]
        cases vbit (s i).mate y <;> cases vbit (g i) y <;> cases e i <;> cases x i <;> decide)

#print axioms jSpace
#print axioms bSpace
end
end Seven.Tower.Uniform
