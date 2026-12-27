import Descent.GlobalTwo
import Descent.GlobalOddUnits

namespace Seven.Descent.Global

open NumberField
noncomputable section

set_option maxHeartbeats 1000000
namespace Dya

variable {a : Side}

def sqV (a : Side) (v : V) : V :=
  let (i,j,k,l) := v
  let (u,w) := (k*k+3*l*l,2*k*l)
  let (b,c) : ℤ × ℤ := match a with
  | .J => (2,1)
  | .B => (-3,2)
  (i*i+3*j*j+b*u+3*c*w,2*i*j+b*w+c*u,2*(i*k+3*j*l)+u,2*(i*l+j*k)+w)

theorem sqV_val (a : Side) (v : V) : val a (sqV a v) = val a v ^ 2 := by
  rcases v with ⟨i,j,k,l⟩
  cases a
  · simp [sqV,val,elem,FirstPair.coord]
    linear_combination - ((k : O .J) + l * s .J)^2 * z_sq_J -
      ((j : O .J)^2 + 2*j*l*z .J + (l : O .J)^2*(z .J+2+s .J) +
        2*k*l) * s_sq .J
  · simp [sqV,val,elem,FirstPair.coord]
    linear_combination - ((k : O .B) + l * s .B)^2 * z_sq_B -
      ((j : O .B)^2 + 2*j*l*z .B + (l : O .B)^2*(z .B-3+2*s .B) +
        4*k*l) * s_sq .B

def squares (a : Side) : List ℤ :=
  (List.range 256).map (fun i => code (sqV a (vector i)))

def pi (a : Side) : O a :=
  match a with
  | .J => elem .J 1 1 0 0
  | .B => elem .B 1 (-1) 0 0

theorem above_two (a : Side) : above a 2 = [pi a] := by cases a <;> rfl

theorem pi_prime (a : Side) : Prime (pi a) ∧ pi a ∣ 2 :=
  (packets a (by decide : 2 ∈ support)).all _ (by simp [above_two])

theorem pi_norm (a : Side) : Ideal.absNorm (ideal (pi a)) = 4 :=
  norm_abs (n := 4) (by cases a <;> decide +kernel)

theorem pi_pow (a : Side) : pi a ^ 6 ∣ (8 : O a) ∧ (8 : O a) ∣ pi a ^ 6 := by
  let b := 1 + pi a
  let c := 3 - pi a
  have hp : pi a ^ 2 = 2*b := by apply RingOfIntegers.ext; cases a <;> decide +kernel
  have hc : b*c = 1 := by apply RingOfIntegers.ext; cases a <;> decide +kernel
  have he : pi a ^ 6 = 8 * b^3 := by rw [pow_mul (pi a) 2 3,hp]; ring
  rw [he]
  exact ⟨⟨c^3,by rw [mul_assoc,← mul_pow,hc,one_pow,mul_one]⟩,dvd_mul_right _ _⟩

theorem reduced {x : O a} : LocalSquare (ideal (pi a)) x →
    ∃ y : O a, (8 : O a) ∣ x-y^2 := by
    intro h
    obtain ⟨r,hr⟩ := h
    let I := ideal (pi a)
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 6 r)
    have hm : x - b^2 ∈ I^6 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,sq,map_mul,hb,← map_mul,← hr]
      exact sub_self _
    rw [show I = Ideal.span {pi a} from rfl,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
    exact ⟨b,dvd_trans (pi_pow a).2 hm⟩

theorem lift {x y : O a} (hx : x ∉ ideal (pi a)) (h : (8 : O a) ∣ x-y^2) :
    LocalSquare (ideal (pi a)) x := by
  let I := ideal (pi a)
  let _ : I.IsMaximal := maximal (pi_prime a).1
  have h2 : (2 : O a) ∈ I := Ideal.mem_span_singleton.mpr (pi_prime a).2
  have hy : y ∉ I := by
    intro hm
    apply hx
    have hd : x-y^2 ∈ I := Ideal.mem_span_singleton.mpr
      (dvd_trans (dvd_trans (pi_prime a).2 (show (2 : O a) ∣ 8 from ⟨4,by norm_num⟩)) h)
    exact (I.sub_mem_iff_left (show y^2 ∈ I by rw [sq]; exact I.mul_mem_left y hm)).mp hd
  let f := algebraMap (O a) (completeAt I)
  let J := I.map f
  let _ : IsAdicComplete J (completeAt I) := AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  obtain ⟨b,hb⟩ := h
  apply square_of_dyadic_error (I := J) (c := f b) (completion_unit hy)
  · simpa [map_ofNat] using (Ideal.mem_map_of_mem f h2)
  · simpa [f,map_ofNat] using congrArg f hb

theorem square_code {x : V} (h : LocalSquare (ideal (pi a)) (val a x)) : code x ∈ squares a := by
  obtain ⟨y,hy⟩ := reduced h
  obtain ⟨i,b,rfl⟩ := mod_four y
  refine List.mem_map.mpr ⟨i,List.mem_range.mpr i.isLt,?_⟩
  apply Eq.symm
  apply eight (a := a)
  rw [sqV_val]
  simpa only [sub_add_sub_cancel] using dvd_add hy (square_mod_eight (val a (vector i)) b)

theorem of_square_code {x : V} (hx : val a x ∉ ideal (pi a)) (h : code x ∈ squares a) :
    LocalSquare (ideal (pi a)) (val a x) := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp h
  apply lift hx (y := val a (vector i))
  rw [← sqV_val]
  exact of_eight hi.symm

end Dya

end
end Seven.Descent.Global
