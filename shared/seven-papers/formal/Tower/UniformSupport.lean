import Tower.UniformParity
import Descent.GlobalSelmer
namespace Seven.Tower.Uniform
open Seven.Tower.Primes Seven.Tower.Packets
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Seven.Descent Seven.Descent.Global
variable {a : Side} {n : ℕ}

abbrev Class (a : Side) := Sq (K a)
abbrev Old (a : Side) (ps : List ℕ) := {y : Class a // Supported ps y}

def intRep (x : Class a) : O a := (integral_representative x).choose
lemma intRep_spec (x : Class a) : intRep x ≠ 0 ∧ image (intRep x) = x :=
  (integral_representative x).choose_spec

def vbit (g : O a) (x : Class a) : Bool :=
  !decide (Even (multiplicity g (intRep x)))

lemma vbit_eq {g : O a} (hg : Prime g) (x : Class a) {z : O a}
    (hz : z ≠ 0) (he : image z = x) :
    vbit g x = false ↔ Even (multiplicity g z) := by
  simp only [vbit,Bool.not_eq_false',decide_eq_true_eq]
  exact even_class (intRep_spec x).1 hz hg ((intRep_spec x).2.trans he.symm)

lemma vbit_image {g z : O a} (hg : Prime g) (hz : z ≠ 0) :
    vbit g (image z) = !decide (Even (multiplicity g z)) := by
  have := vbit_eq hg (image z) hz rfl
  by_cases h : Even (multiplicity g z) <;> simp_all

lemma vbit_unit {g z : O a} (hg : Prime g) (hz : ¬g ∣ z) :
    vbit g (image z) = false := by
  rw [vbit_image hg (show z ≠ 0 from fun h => hz (by rw [h]; exact dvd_zero _)),
    multiplicity_eq_zero_of_not_dvd hz]
  decide

lemma vbit_self {g : O a} (hg : Prime g) : vbit g (image g) = true := by
  rw [vbit_image hg hg.ne_zero,hg.irreducible.multiplicity_self]
  decide

def ordChar {g : O a} (hg : Prime g) : Class a →* Sign where
  toFun x := tok (vbit g x)
  map_one' := by
    have he : image (1 : O a) = 1 := by simp [image,cl_one]
    rw [(vbit_eq hg 1 one_ne_zero he).mpr (by simp)]
    rfl
  map_mul' x y := by
    obtain ⟨s,hs,rfl⟩ := integral_representative x
    obtain ⟨t,ht,rfl⟩ := integral_representative y
    rw [← img_mul hs ht,vbit_image hg (mul_ne_zero hs ht),vbit_image hg hs,
      vbit_image hg ht,multiplicity_mul hg (FiniteMultiplicity.of_not_isUnit hg.not_isUnit
        (mul_ne_zero hs ht)),← tok_xor]
    by_cases h : Even (multiplicity g s) <;> by_cases k : Even (multiplicity g t) <;>
      simp [Nat.even_add,h,k]

@[simp] lemma ord_apply {g : O a} (hg : Prime g) (x : Class a) :
    ordChar hg x = tok (vbit g x) := rfl

lemma vbit_mul {g : O a} (hg : Prime g) (x y : Class a) :
    vbit g (x*y) = (vbit g x ^^ vbit g y) :=
  tok_inj ((map_mul (ordChar hg) x y).trans (tok_xor _ _).symm)

lemma unram {p : ℕ} {x : Class a} :
    Unramified p x ↔ ∀ g : O a, Prime g → g ∣ (p:O a) → vbit g x = false := by
  constructor
  · intro h g hg hd
    exact (vbit_eq hg x (intRep_spec x).1 (intRep_spec x).2).mpr
      (h _ (intRep_spec x).1 (intRep_spec x).2 _ hg hd)
  exact fun h _ hz he g hg hd => (vbit_eq hg _ hz he).mp (h g hg hd)

lemma unram_prod {I : Type} [Fintype I] {p : ℕ} (f : I → Class a)
    (h : ∀ i, Unramified p (f i)) : Unramified p (∏ i, f i) := by
  rw [unram]
  intro g hg hd
  apply tok_inj
  change ordChar hg _ = 1
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => congrArg tok ((unram.mp (h i)) _ hg hd)

lemma unram_mul {p : ℕ} {x y : Class a} (h : Unramified p x) (k : Unramified p y) :
    Unramified p (x*y) := by
  rw [unram]
  intro g hg hd
  rw [vbit_mul hg,(unram.mp h) _ hg hd,(unram.mp k) _ hg hd]; rfl

lemma coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) {g : O a}
    (hg : Prime g) (hd : g ∣ (p : O a)) : ¬g ∣ (q : O a) := by
  have e : IsCoprime (p : O a) (q : O a) := by
    have h := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ q by
      rw [Nat.dvd_prime hq]; exact not_or.mpr ⟨hp.ne_one,hne⟩)
    simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom (O a))
  exact fun he => hg.not_isUnit (e.isUnit_of_dvd' hd he)

lemma away {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) {g : O a}
    (hd : g ∣ (q:O a)) (b : Bool) : Unramified p (useBit (image g) b) := by
  rw [unram]
  intro t ht htp
  cases b
  · apply tok_inj
    exact map_one (ordChar ht)
  exact vbit_unit ht (fun h => coprime hp hq hne ht htp (h.trans hd))

def rat (a : Side) (p : ℕ) := image (p : O a)

def wordAt {I : Type} [Fintype I] {M : Type*} [CommMonoid M]
    (f : I → M) (x : I → Bool) := ∏ i, useBit (f i) (x i)

lemma map_wordAt {I : Type} [Fintype I] {M N : Type*} [CommMonoid M] [CommMonoid N]
    (h : M →* N) (f : I → M) (x : I → Bool) :
    h (wordAt f x) = wordAt (fun i => h (f i)) x := by simp [wordAt,map_prod]

lemma word_hit {I : Type} [Fintype I] {f : I → Class a} (x : I → Bool)
    {g : O a} (hg : Prime g) (i : I) (h : ∀ j, j ≠ i → vbit g (f j) = false) :
    vbit g (wordAt f x) = (x i && vbit g (f i)) := by
  classical
  apply tok_inj
  change ordChar hg (wordAt f x) = _
  rw [map_wordAt,wordAt,Finset.prod_eq_single i]
  · simp [tok_and]
  · intro j _ hj; cases hx : x j <;> simp [h j hj]
  · simp

structure Batch (ps : List ℕ) (v : Index n → ℕ) : Prop where
  prime : ∀ i, (v i).Prime
  inj : Function.Injective v
  fresh : ∀ i, v i ∉ ps

def Extended (ps : List ℕ) (v : Index n → ℕ) (x : Class a) :=
  ∀ p : ℕ, p.Prime → p ∉ ps → (∀ i, p ≠ v i) → Unramified p x

lemma extend_word {ps : List ℕ} {v : Index n → ℕ} (h : Batch ps v)
    {f : Index n → O a} (hf : ∀ i, f i ∣ (v i : O a)) (x : Bits n) :
    Extended ps v (wordAt (fun i => image (f i)) x) := by
  intro p hp _ hn
  exact unram_prod _ fun i => away hp (h.prime i) (hn _) (hf _) _

lemma old_extend {ps : List ℕ} (hs : Valid ps) (v : Index n → ℕ) (y : Old a ps) :
    Extended ps v y.val := fun p hp hn _ => (good_tests hs _).mp y.property p hp hn

lemma recover_old {ps : List ℕ} (hs : Valid ps) {v : Index n → ℕ}
    {x : Class a} (h : Extended ps v x) (hu : ∀ i, Unramified (v i) x) : Supported ps x := by
  apply (good_tests hs _).mpr
  intro p hp hn
  by_cases e : ∃ i, p = v i
  · obtain ⟨i,rfl⟩ := e; exact hu i
  exact h p hp hn fun i he => e ⟨i,he⟩

#print axioms ordChar
#print axioms recover_old
end
end Seven.Tower.Uniform
