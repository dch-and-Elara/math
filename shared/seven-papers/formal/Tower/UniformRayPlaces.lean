import Tower.UniformFullRay
import Tower.UniformCompletion

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.SignAction
noncomputable section

lemma ray_real {x y : Global.O .B} (h : RayCongruent modulus x y) (ny : y ≠ 0)
    (φ : Global.K .B →+* ℝ) :
    sqMap φ (image x) = sqMap φ (image y) := by
  obtain ⟨t,ht,e⟩ := h.1 φ
  have hy : φ (y : Global.K .B) ≠ 0 := fun a =>
    ny (NumberField.RingOfIntegers.ext (φ.injective (a.trans φ.map_zero.symm)))
  have ht1 : cl t = 1 := (cl_eq _).mpr ⟨Real.sqrt t,(Real.mul_self_sqrt ht.le).symm⟩
  change sqMap φ (cl (x : Global.K .B)) = sqMap φ (cl (y : Global.K .B))
  rw [sqMap_cl,sqMap_cl,e,cl_mul hy ht.ne',ht1,mul_one]

lemma ray_finite (v : Place .B) {p : ℕ} (hp : p.Prime) (hm : p ∣ modulus)
    (overP : v.g ∣ (p : Global.O .B))
    {x y : Global.O .B} (h : RayCongruent modulus x y) (ny : y ≠ 0) :
    sqMap v.embed (image x) = sqMap v.embed (image y) := by
  let I := ideal v.g
  let f := intoRing v
  let J := completionIdeal v
  let _ : I.IsMaximal := maximal v.prime
  let _ : IsAdicComplete J v.Ring := AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  have mp : (modulus : Global.O .B) ∈ I := by
    obtain ⟨k,hk⟩ := hm
    rw [hk,Nat.cast_mul]
    exact I.mul_mem_right _ (Ideal.mem_span_singleton.mpr overP)
  obtain ⟨a,b,hb,eq⟩ := h.2 I (maximal v.prime).isPrime mp
  obtain ⟨u,hu⟩ := completion_unit hb
  let c : v.Ring := f a * ((u⁻¹ : v.Ringˣ) : v.Ring)
  let w : v.Ring := 1+(modulus:v.Ring)*c
  have mulb : w*f b = f b + (modulus:v.Ring)*f a := by
    unfold w c
    rw [add_mul,one_mul,mul_assoc (modulus:v.Ring),mul_assoc (f a),← hu,Units.inv_mul,mul_one]
  have w_square : IsSquare w := by
    by_cases h2 : p = 2
    · subst p
      have two : (2:v.Ring) ∈ J := by
        have ht : (2 : Global.O .B) ∈ I := Ideal.mem_span_singleton.mpr overP
        simpa only [map_ofNat] using Ideal.mem_map_of_mem f ht
      have e8 : (modulus:v.Ring) = 8*((modulus/8:ℕ):v.Ring) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun k : ℕ => (k:v.Ring))
          (Nat.mul_div_cancel' eight_dvd_modulus).symm
      apply square_of_dyadic_error (I := J) (y := 1) (c := ((modulus/8:ℕ):v.Ring)*c) isUnit_one two
      dsimp only [w]
      rw [one_pow,add_sub_cancel_left,e8,mul_assoc]
    · have ht : (2:Global.O .B) ∉ I := by
        intro e
        exact coprime hp Nat.prime_two h2 v.prime overP (by
          simpa using Ideal.mem_span_singleton.mp e)
      apply square_of_unit_derivative (I := J) (y := 1)
      · simpa only [mul_one,map_ofNat] using completion_unit ht
      dsimp only [w]
      rw [one_pow,add_sub_cancel_left]
      apply J.mul_mem_right
      simpa only [map_natCast] using Ideal.mem_map_of_mem f mp
  let j := algebraMap v.Ring v.L
  have eq' : v.incl x = v.incl y * j w := by
    have hbc : v.incl b ≠ 0 := by
      intro e
      apply hb
      rw [v.inj (e.trans v.incl.map_zero.symm)]
      exact I.zero_mem
    apply mul_right_cancel₀ hbc
    have e := congrArg v.incl eq
    change j (f x) * j (f b) = (j (f y)*j w)*j (f b)
    rw [mul_assoc,← map_mul j w, mulb]
    simpa only [Place.incl,RingHom.comp_apply,map_mul,map_add,map_natCast] using e
  have yn : v.incl y ≠ 0 := fun e => ny (v.inj (e.trans v.incl.map_zero.symm))
  have wn : j w ≠ 0 := by
    apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    intro hw
    have wm : w ∈ J := hw ▸ J.zero_mem
    have err : (modulus:v.Ring)*c ∈ J := J.mul_mem_right _
      (by simpa only [map_natCast] using Ideal.mem_map_of_mem f mp)
    have one : (1:v.Ring) ∈ J := by
      simpa only [w,add_sub_cancel_right] using J.sub_mem wm err
    exact (completionIdeal_maximal v).isPrime.one_notMem one
  have hW : cl (j w) = 1 := (cl_eq _).mpr (w_square.map j)
  change sqMap v.embed (cl (x : Global.K .B)) = sqMap v.embed (cl (y : Global.K .B))
  rw [sqMap_cl,sqMap_cl,Place.embed_int,Place.embed_int,eq',cl_mul yn wn,
    hW,mul_one]

theorem ray_old_places {ps : List ℕ} (valid : Valid ps) (sub : ps ⊆ oldSupport)
    {x y : Global.O .B} (h : RayCongruent modulus x y) (ny : y ≠ 0) :
    ∀ p, p = 0 ∨ p ∈ ps → localize .B p (image x) = localize .B p (image y) := by
  intro p hp
  cases p with
  | zero =>
    funext φ
    exact ray_real h ny φ
  | succ p =>
    have member : p+1 ∈ ps := hp.resolve_left (by omega)
    have supported := valid.subset _ member
    have prime := rational_prime supported
    funext w
    exact ray_finite w.val prime (old_divides_conductor (sub member))
      ((packets .B supported).all _ w.property).2 h ny

theorem FullPrimeFamily.old_ray {B : Built} (F : FullPrimeFamily B)
    {ps : List ℕ} (valid : Valid ps) (sub : ps ⊆ oldSupport) {p : ℕ} (hp : F.family.D.good p) :
    ∀ l, l = 0 ∨ l ∈ ps →
      localize .B l (image (F.family.gen p)) =
        localize .B l (image (a := .B) (initial (side p))) := by
  apply ray_old_places valid sub (F.congruent p hp)
  rw [← F.family.seed_gen (side p)]
  exact (F.family.split _ (F.family.good_seed _)).left.ne_zero

#print axioms ray_old_places
#print axioms FullPrimeFamily.old_ray
end
end Seven.Tower.Uniform
