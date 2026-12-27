import Tower.NormCohomology
import Tower.ComponentTrace

namespace Seven.Tower.Norm.Coeff
open Seven.Characters Finset
noncomputable section

variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N]

def translate (f : M →+ N) (k : Cube n) : (Cube n → M) →+ (Cube n → N) where
  toFun x i := f (x (i+k))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def fourier (a : Cube n) (M : Type) [AddCommGroup M] : (Cube n → M) →+ M where
  toFun x := ∑ i, entry a i • x i
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,sum_add_distrib]

def cubeDiagonal (a : Cube n) (M : Type) [AddCommGroup M] : M →+ (Cube n → M) where
  toFun x i := entry a i • x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add]

lemma shifted (a i k : Cube n) : entry a (i+k) = entry a i * entry a k := by
  rw [entry,dot_add_right,sign_add]; rfl

def bit (a k : Cube n) := decide (dot a k ≠ 0)

lemma bit_action (a k : Cube n) (f : M →+ M) (x : M) :
    (if bit a k then -f else f) x = entry a k • f x := by
  unfold bit entry sign
  by_cases h : dot a k = 0 <;> simp [h]

lemma fourier_eqv (a k : Cube n) (f : M →+ M) (x : Cube n → M) :
    fourier a M (translate f k x) = (if bit a k then -f else f) (fourier a M x) := by
  rw [bit_action]
  change ∑ i, entry a i • f (x (i+k)) = entry a k • f (∑ i, entry a i • x i)
  rw [map_sum,smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ ?_
  intro i
  change _ = entry a k • f (entry a (i+k) • x (i+k))
  rw [map_zsmul,smul_smul,← shifted a k (i+k),
    show k+(i+k) = i by rw [add_comm k,add_assoc,cube_add_self,add_zero]]

lemma cubeDiagonal_eqv (a k : Cube n) (f : M →+ M) (x : M) :
    cubeDiagonal a M ((if bit a k then -f else f) x) = translate f k (cubeDiagonal a M x) := by
  rw [bit_action]
  funext i
  change entry a i • entry a k • f x = f (entry a (i+k) • x)
  rw [smul_smul,map_zsmul,shifted]

variable {S : Sites} (C : Coeff S) (χ : S.G → Cube n)

/-- Weil restriction over the ground field in geometric product coordinates. -/
def weil : Coeff S where
  M := Cube n → C.M
  ab := inferInstance
  act g := translate (C.act g) (χ g)
  L v := Cube n → C.L v
  abv _ := inferInstance
  embed v := translate (C.embed v) 0
  localAct v g := translate (C.localAct v g) (χ (S.res v g))

def line (a : Cube n) : Coeff S := C.twist fun g => bit a (χ g)

def restriction (a : Cube n) : (C.line χ a).Hom (C.weil χ) where
  f := cubeDiagonal a C.M
  fv v := cubeDiagonal a (C.L v)
  eqv g := cubeDiagonal_eqv a (χ g) (C.act g)
  eqv_v v g := cubeDiagonal_eqv a (χ (S.res v g)) (C.localAct v g)
  nat v x := by
    change C.M at x
    funext i
    change entry a i • C.embed v x = C.embed v (entry a (i+0) • x)
    rw [add_zero]
    exact (map_zsmul (C.embed v) (entry a i) x).symm

def corestriction (a : Cube n) : (C.weil χ).Hom (C.line χ a) where
  f := fourier a C.M
  fv v := fourier a (C.L v)
  eqv g := fourier_eqv a (χ g) (C.act g)
  eqv_v v g := fourier_eqv a (χ (S.res v g)) (C.localAct v g)
  nat v x := by
    change ∑ i, entry a i • C.embed v (x (i+0)) = C.embed v (∑ i, entry a i • x i)
    simp [map_sum]

end
#print axioms restriction
#print axioms corestriction
end Seven.Tower.Norm.Coeff
