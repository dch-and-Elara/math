import Tower.DetectArchive

namespace Seven.Tower.Detection
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive
noncomputable section

/-- Local square test in the form actually needed at all places above 2.
The identity y·z = 1+2e certifies a unit, independently of the splitting of 2. -/
theorem eight (y w c b : O .J) (hu : y*w = 1+2*b) :
    localize .J 2 (cl ((y^2 + 8*c : O .J) : E)) = 1 := by
  apply (finite_square (p:=1) _).mpr
  intro v
  let I := ideal v.val.g
  let _ : I.IsMaximal := maximal v.val.prime
  have h2 : (2 : O .J) ∈ I := by
    have hh := (places_complete (a:=.J) (p:=2) (by decide) I).mpr ⟨v,rfl⟩
    simpa using hh.2
  have h : y ∉ I := by
    intro hy
    have ht := I.mul_mem_right w hy
    rw [hu] at ht
    exact (maximal v.val.prime).isPrime.one_notMem
      ((I.add_mem_iff_left (I.mul_mem_right b h2)).mp ht)
  let f := algebraMap (O .J) (completeAt I)
  let J := I.map f
  let _ : IsAdicComplete J (completeAt I) :=
    AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  apply square_of_dyadic_error (I:=J) (c:=f c) (completion_unit h)
  · simpa [map_ofNat] using Ideal.mem_map_of_mem f h2
  · simp [f,I,map_ofNat]

theorem square_factor {x : E} (s : E) (y w c b : O .J)
    (hs : s ≠ 0) (hu : y*w = 1+2*b)
    (he : x = s^2 * ((y^2 + 8*c : O .J) : E)) :
    localize .J 2 (cl x) = 1 := by
  rw [he]
  by_cases h : ((y^2 + 8*c : O .J) : E) = 0
  · simp [h,cl]
  rw [cl_mul (pow_ne_zero 2 hs) h,(cl_eq _).mpr ⟨s,sq s⟩,one_mul]
  exact eight y w c b hu

def co (i j k l : ℤ) : O .J :=
  i + j*z .J + k*z .J^2 + l*z .J^3

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem dyadic_19 : localize .J 2 (cl 19) = 1 := by
  apply square_factor 1 (co (-2) 1 (-1) 0) (co 0 1 1 0) (co 2 1 (-1) 0) (co 0 1 (-2) (-1))
  · exact one_ne_zero
  · apply NumberField.RingOfIntegers.ext; decide +kernel
  · decide +kernel

theorem dyadic_79 : localize .J 2 (cl 79) = 1 := by
  apply square_factor 1 (co 0 1 1 (-2)) (co 0 1 1 0) (co 12 9 (-4) (-4)) (co 2 11 (-3) (-7))
  · exact one_ne_zero
  · apply NumberField.RingOfIntegers.ext; decide +kernel
  · decide +kernel

def quad : Witness := .quadratic (-1) (-1) 1 8 4 71969 71416 1 0
def rat : Witness := .rational 5 4 574141145 1

theorem same (p : ℕ) (x y : Sq E) (he : localize .J p (x*y) = 1) :
    localize .J p x = localize .J p y := by
  rw [map_mul] at he
  exact mul_right_cancel (he.trans (by rw [← map_mul,sq_id,map_one]))

theorem dyadic_h1 : localize .J 2 (cl h) = localize .J 2 (witnessClass J1 quad) := by
  apply same
  have hq : quad.squareclassRepresentative J1.twist (theta .J) ≠ 0 := by decide +kernel
  change localize .J 2 (cl h * cl (quad.squareclassRepresentative J1.twist (theta .J))) = 1
  rw [← cl_mul h_ne hq]
  apply square_factor 4 (co 1 1 (-1) 1) (co 1 1 1 1) (co 97 (-50) (-49) 20) (co (-4) (-16) 8 10)
  · norm_num
  · apply NumberField.RingOfIntegers.ext; decide +kernel
  · decide +kernel

theorem dyadic_h2 : localize .J 2 (cl h) =
    localize .J 2 (witnessClass Archive.J2 .branch) * localize .J 2 (witnessClass Archive.J2 rat) := by
  change localize .J 2 (cl h) =
    localize .J 2 (cl (Witness.branch.squareclassRepresentative Archive.J2.twist (theta .J))) *
    localize .J 2 (cl (rat.squareclassRepresentative Archive.J2.twist (theta .J)))
  rw [← map_mul]
  apply same
  have hb : Witness.branch.squareclassRepresentative Archive.J2.twist (theta .J) ≠ 0 := by decide +kernel
  have hr : rat.squareclassRepresentative Archive.J2.twist (theta .J) ≠ 0 := by decide +kernel
  rw [← cl_mul hb hr,← cl_mul h_ne (mul_ne_zero hb hr)]
  apply square_factor (2*1617299) (co 1 (-2) 0 0) 1 (co 333 (-183) (-163) 73) (co 0 (-1) 0 0)
  · norm_num
  · apply NumberField.RingOfIntegers.ext; decide +kernel
  · decide +kernel

theorem real_h {d : ℕ} (hn : d ≠ 0) :
    localize .J 0 (cl h) =
    localize .J 0 (cl ((Witness.real (-1)).squareclassRepresentative (-(d:ℤ)) (theta .J))) := by
  let q := 8 - 5*root .J - 4*root .J^2 + 2*root .J^3
  have hq : h * (1+theta .J) = 2*q^2 := by unfold q; decide +kernel
  have hd : (d:E) ≠ 0 := by exact_mod_cast hn
  have he : (Witness.real (-1)).squareclassRepresentative (-(d:ℤ)) (theta .J) =
      (d:E) * (1+theta .J) := by simp [Witness.squareclassRepresentative];ring
  rw [he]
  apply same
  have ht : 1+theta .J ≠ 0 := by decide +kernel
  rw [← cl_mul h_ne (mul_ne_zero hd ht),localize_real]
  intro φ
  rw [mul_left_comm,hq,map_mul,map_mul,map_pow,map_ofNat,map_natCast]
  positivity

end
#print axioms dyadic_19
#print axioms dyadic_79
#print axioms dyadic_h1
#print axioms dyadic_h2
#print axioms real_h
end Seven.Tower.Detection