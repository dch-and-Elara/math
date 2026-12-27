import Tower.UniformBasis
import Tower.PrimeSystem
import Descent.FirstPairRows
namespace Seven.Tower.Uniform
open Seven.Tower.Primes Seven.Tower.Packets
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Seven.Descent Seven.Descent.FirstPair NumberField
open scoped QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime]

lemma nonsq_small (h : Norm.Signs p) :
    ¬ IsSquare (3:ZMod p) ∧ ¬ IsSquare (33:ZMod p) := by
  have hd := h.2.1
  have hn (n : ℕ) (hn : 0 < n) (hn' : n ≤ 33) : (n:ZMod p) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt hn (by omega)
  have h2 : (2:ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by decide)
  have hm : (-1:ZMod p) ≠ 1 := fun he => h2 (by linear_combination -he)
  have he : p/2=(p-1)/2 := by obtain ⟨b,hb⟩ := h.1; omega
  exact ⟨Global.ns _ (by simpa using hn 3 (by decide) (by decide)) (by rw [he,h.2.2.1];exact hm),
    Global.ns _ (by simpa using hn 33 (by decide) (by decide)) (by rw [he,h.2.2.2];exact hm)⟩

theorem inert_J (h : Norm.Signs p) : Prime (p : Global.O .J) := by
  apply Global.inert _ (nonsq_small h).1
  have he : (1+4*Global.dmod p .J).norm = 33 := by
    simp [Global.dmod,QuadraticAlgebra.norm_def]
    <;> ring
  rw [he];exact (nonsq_small h).2

def conjO : O →+* O where
  toFun x := ⟨star x.val,QuadraticAlgebra.isIntegral_star_iff.mpr x.property⟩
  map_zero' := Subtype.ext (star_zero _)
  map_one' := Subtype.ext (star_one _)
  map_add' x y := Subtype.ext (star_add _ _)
  map_mul' x y := Subtype.ext (by
    change star (x.val*y.val) = star x.val * star y.val
    rw [star_mul,mul_comm])

@[simp] lemma conj_s : conjO s = s := by apply RingOfIntegers.ext; decide +kernel
@[simp] lemma conj_z : conjO z = 1-z := by apply RingOfIntegers.ext; decide +kernel
@[simp] lemma conj_twice (x : O) : conjO (conjO x) = x := Subtype.ext (star_star _)

variable {g : O}
lemma residue_linear (x : k p) : ∃ i j : ℕ, x = i+j*w p := by
  obtain ⟨i,j⟩ := x
  refine ⟨i.val,j.val,?_⟩
  ext <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
    ZMod.natCast_zmod_val,w] <;> simp

lemma all_fixed (r : Reduction p g) (h : g ∣ conjO g) (x : O) :
    r.map (conjO x) = r.map x := by
  obtain ⟨i,j,hx⟩ := residue_linear (r.map x)
  have hd : g ∣ x-(i+j*s) := (r.map_zero_iff _).mp (by simp [hx])
  have hd' := h.trans (map_dvd conjO hd)
  have ht := (r.map_zero_iff _).mpr hd'
  simpa [hx,sub_eq_zero] using ht

lemma not_fixed [Fact (¬ IsSquare (3:ZMod p))] (r : Reduction p g) :
    ¬g ∣ conjO g := by
  intro h
  have eq := all_fixed r h z
  rw [conj_z,map_sub,map_one] at eq
  have hz : z^2 = z + 2*s - 3 := by apply RingOfIntegers.ext; decide +kernel
  have he := congrArg r.map hz
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,Reduction.map_s] at he
  have hu : 8*w p = 11 := by
    linear_combination -4*he + (1-2*r.map z)*eq
  have hi := congrArg QuadraticAlgebra.im hu
  have h8 : (8:ZMod p) = 0 := by simpa [w] using hi
  have hr := congrArg QuadraticAlgebra.re hu
  have h11 : (0:ZMod p) = 11 := by simpa [w] using hr
  exact one_ne_zero (α:=ZMod p) (by linear_combination 7*h8 + 5*h11)

lemma mate_norm {m : O} (hp : p.Prime) (he : (p:O) = g*m)
    (hn : Algebra.norm ℚ g.val = (p:ℚ)^2) :
    Algebra.norm ℚ m.val = (p:ℚ)^2 := by
  have hq : (p:K) = g.val*m.val := by
    simpa only [map_natCast,map_mul] using congrArg (algebraMap O K) he
  have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 h0)
  conv_lhs => lhs; rw [← hn]
  rw [← map_mul,← hq,Algebra.norm_natCast,show Module.finrank ℚ K = 4 from Global.degree .B]
  ring

theorem split_B (h : Norm.Signs p) (hd : g ∣ (p:O))
    (hn : Algebra.norm ℚ g.val = (p:ℚ)^2) : Nonempty (Split p g) := by
  let _ : Fact (¬IsSquare (3:ZMod p)) := ⟨(nonsq_small h).1⟩
  let r := reduction hd hn
  have prime {x : O} (hr : Reduction p x) (hx : x ∣ (p:O)) : Prime x := by
    have : principal x ≠ ⊥ := by
      intro e
      have hu : (p:O) ∈ principal x := Ideal.mem_span_singleton.mpr hx
      rw [e,Ideal.mem_bot] at hu
      exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hu
    exact (Ideal.span_singleton_prime (show x ≠ 0 by intro he; simp [principal,he] at this)).mp hr.maximal.isPrime
  obtain ⟨m,hm⟩ := hd
  have mh := mate_norm (Fact.out : p.Prime) hm hn
  let t := reduction (show m ∣ (p:O) from ⟨g,hm.trans (mul_comm _ _)⟩) mh
  have pg := prime r ⟨_,hm⟩
  have pm := prime t ⟨g,hm.trans (mul_comm _ _)⟩
  refine ⟨⟨m,hm,pg,pm,?_⟩⟩
  intro hd'
  have h1 : g ∣ conjO g * conjO m := by
    rw [← map_mul,← hm,map_natCast]; exact ⟨_,hm⟩
  exact not_fixed r ((pg.dvd_or_dvd h1).elim id fun h =>
    h.trans (map_dvd conjO (pg.associated_of_dvd pm hd').dvd'))

#print axioms inert_J
#print axioms split_B
end
end Seven.Tower.Uniform
