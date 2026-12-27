import Tower.UniformRows
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

namespace Seven.Tower.Uniform
open Seven.Descent.Global IsDiscreteValuationRing
noncomputable section
set_option linter.unusedSectionVars false

lemma sign_sq (x : Sign) : x*x = 1 := by
  rw [← tok_read x,← tok_xor,Bool.xor_self,tok_false]

def residueSign (F : Type*) [Field F] [Finite F] : Fˣ →* Sign := by
  classical
  let _ := Fintype.ofFinite F
  exact {
    toFun := fun u => tok (decide (quadraticChar F u.val ≠ 1))
    map_one' := by simp
    map_mul' := fun u v => by
      change tok (decide (quadraticChar F (u.val*v.val) ≠ 1)) = _
      rw [map_mul]
      rcases quadraticChar_dichotomy u.ne_zero with h|h <;>
        rcases quadraticChar_dichotomy v.ne_zero with k|k <;> simp [h,k,sign_sq] }

open Classical in
lemma residueSign_eq (F : Type*) [Field F] [Finite F] (u : Fˣ) :
    residueSign F u = tok (decide (¬ IsSquare u.val)) := by
  classical
  let _ := Fintype.ofFinite F
  unfold residueSign
  change tok (decide (quadraticChar F u.val ≠ 1)) = _
  exact congrArg tok (decide_eq_decide.mpr (not_congr (quadraticChar_one_iff_isSquare u.ne_zero)))

def exponentSign : Multiplicative ℤ →* Sign where
  toFun n := Multiplicative.ofAdd (n.toAdd : ZMod 2)
  map_one' := rfl
  map_mul' n m := by
    change Multiplicative.ofAdd ((n.toAdd+m.toAdd : ℤ) : ZMod 2) =
      Multiplicative.ofAdd ((n.toAdd:ZMod 2)+(m.toAdd:ZMod 2))
    rw [Int.cast_add]

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {t : R} (ht : Irreducible t)

def uniformizerUnit : Kˣ :=
  Units.mk0 (algebraMap R K t) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero)

def assemble : Rˣ × Multiplicative ℤ →* Kˣ where
  toFun a := Units.map (algebraMap R K).toMonoidHom a.1 * (uniformizerUnit ht)^a.2.toAdd
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [show (a.2*b.2).toAdd = a.2.toAdd+b.2.toAdd from rfl,zpow_add]
    ac_rfl

lemma assemble_eq (u : Rˣ) (n : ℤ) :
    ((assemble ht (u,Multiplicative.ofAdd n) : Kˣ) : K) =
      algebraMap R K u.val * (algebraMap R K t)^n := by
  change _ * (((uniformizerUnit ht)^n : Kˣ) : K) = _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

lemma assemble_injective : Function.Injective (assemble (K:=K) ht) := by
  rintro ⟨u,n⟩ ⟨v,m⟩ e
  change assemble ht (u,Multiplicative.ofAdd n.toAdd) =
    assemble ht (v,Multiplicative.ofAdd m.toAdd) at e
  have eq : algebraMap R K u.val * (algebraMap R K t)^n.toAdd =
      algebraMap R K v.val * (algebraMap R K t)^m.toAdd := by
    simpa only [assemble_eq] using congrArg Units.val e
  let k : ℤ := max (-n.toAdd) (-m.toAdd)
  have hn : 0 ≤ n.toAdd+k := by have := le_max_left (-n.toAdd) (-m.toAdd); dsimp [k]; omega
  have hm : 0 ≤ m.toAdd+k := by have := le_max_right (-n.toAdd) (-m.toAdd); dsimp [k]; omega
  have ht0 : algebraMap R K t ≠ 0 := (uniformizerUnit (K:=K) ht).ne_zero
  have eq' : u.val * t^(n.toAdd+k).toNat = v.val * t^(m.toAdd+k).toNat := by
    apply IsFractionRing.injective R K
    simpa only [map_mul,map_pow,← zpow_natCast,Int.toNat_of_nonneg hn,Int.toNat_of_nonneg hm,
      zpow_add₀ ht0,← mul_assoc] using congrArg (fun z => z*(algebraMap R K t)^k) eq
  have np := unit_mul_pow_congr_pow ht ht u v _ _ eq'
  have nu := unit_mul_pow_congr_unit ht u v _ _ eq'
  have ne' : n.toAdd = m.toAdd := by omega
  exact Prod.ext nu (Multiplicative.toAdd.injective ne')

lemma assemble_surjective : Function.Surjective (assemble (K:=K) ht) := by
  intro x
  obtain ⟨n,u,h⟩ := exists_units_eq_smul_zpow_of_irreducible ht x.ne_zero
  refine ⟨(u,Multiplicative.ofAdd n),Units.ext ?_⟩
  rw [assemble_eq, h,Units.smul_def,Algebra.smul_def]

def normalize : Kˣ ≃* (Rˣ × Multiplicative ℤ) :=
  (MulEquiv.ofBijective (assemble ht) ⟨assemble_injective ht,assemble_surjective ht⟩).symm

lemma normalize_apply (u : Rˣ) (n : ℤ) :
    normalize (K:=K) ht (assemble ht (u,Multiplicative.ofAdd n)) = (u,Multiplicative.ofAdd n) :=
  (normalize (K:=K) ht).apply_symm_apply _

def unitCoordinates (χ : Rˣ →* Sign) : Kˣ →* Coord :=
  (exponentSign.comp (MonoidHom.snd _ _)).prod (χ.comp (MonoidHom.fst _ _)) |>.comp
    (normalize ht).toMonoidHom

lemma coor_sq (x : Coord) : x*x = 1 :=
  Prod.ext (sign_sq x.1) (sign_sq x.2)

def squareCoordinates (χ : Rˣ →* Sign) : Sq K →* Coord :=
  QuotientGroup.lift _ (unitCoordinates ht χ) (by
    rintro x ⟨u,rfl⟩
    rw [MonoidHom.mem_ker,show (powMonoidHom (α := Kˣ) 2) u = u^2 from rfl,map_pow,sq,coor_sq])

lemma squareCoordinates_apply (χ : Rˣ →* Sign) (u : Rˣ) (n : ℕ) :
    squareCoordinates (K:=K) ht χ (cl (algebraMap R K (u.val*t^n))) =
      (Multiplicative.ofAdd (n : ZMod 2), χ u) := by
  have e : algebraMap R K (u.val*t^n) = (assemble ht (u,Multiplicative.ofAdd (n:ℤ))).val := by
    rw [assemble_eq,map_mul,map_pow,zpow_natCast]
  rw [e,cl_unit]
  change unitCoordinates ht χ (assemble ht (u,Multiplicative.ofAdd (n:ℤ))) = _
  simp only [unitCoordinates,MonoidHom.comp_apply,MonoidHom.prod_apply,MulEquiv.coe_toMonoidHom,
    normalize_apply,MonoidHom.snd_apply,MonoidHom.fst_apply]
  change (Multiplicative.ofAdd ((n:ℤ):ZMod 2),χ u) = _
  rw [Int.cast_natCast]

#print axioms normalize
#print axioms squareCoordinates_apply
end
end Seven.Tower.Uniform
