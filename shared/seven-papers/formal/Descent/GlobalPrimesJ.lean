import Descent.GlobalResidue

namespace Seven.Descent.Global
open NumberField
noncomputable section

variable {a : Side}

structure Packet (p : ℕ) (xs : List (O a)) : Prop where
  all : ∀ x ∈ xs, Prime x ∧ x ∣ (p : O a)
  cover : (p : O a) ∣ xs.prod ^ 4
  distinct : xs.Pairwise (fun x y => ¬ x ∣ y)

theorem apart {x y : O a} {m n : ℤ} {c : ℕ} (hx : (x : K a).norm.norm = (m : ℚ))
    (hs : (↑(x+c*y) : K a).norm.norm = (n : ℚ)) (h : ¬m.natAbs ∣ n.natAbs) : ¬x ∣ y := by
  intro hd
  apply h
  rw [← norm_abs hx,← norm_abs hs]
  exact Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
      (dvd_add dvd_rfl (dvd_mul_of_dvd_right hd _))))

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def unitsJ := [elem .J (-1) 0 0 0, elem .J (-1) 0 1 0, elem .J 0 0 1 0, elem .J 0 1 1 0]

def aboveJ : ℕ → List (O .J)
  | 2 => [elem .J 1 1 0 0]
  | 3 => [elem .J 1 0 (-2) 1]
  | 11 => [elem .J 0 1 (-1) 0, elem .J 1 2 0 0]
  | 19 => [elem .J 19 0 0 0]
  | 71 => [elem .J 2 (-1) 0 1, elem .J 4 (-1) (-4) 2, elem .J 2 (-5) 0 0]
  | 79 => [elem .J 79 0 0 0]
  | 797 => [elem .J 797 0 0 0]
  | 1181 => [elem .J 1181 0 0 0]
  | 3617 => [elem .J 3617 0 0 0]
  | 85121 => [elem .J 85121 0 0 0]
  | _ => []

theorem J2 : Packet 2 (aboveJ 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have d0 : elem .J 1 1 0 0 ∣ (2 : O .J) :=
    ⟨elem .J (-1) 1 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 1 1 0 0) :=
    quad_prime (p := 2) (by decide +kernel) d0 (z .J) 1 1
      (by decide +kernel) (⟨1, by apply RingOfIntegers.ext; decide +kernel⟩)
  change Packet 2 [elem .J 1 1 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .J 14 8 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem J3 : Packet 3 (aboveJ 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have d0 : elem .J 1 0 (-2) 1 ∣ (3 : O .J) :=
    ⟨elem .J 3 1 0 1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 1 0 (-2) 1) :=
    lin_prime (n := (-3)) (by decide +kernel) (by norm_num)
  change Packet 3 [elem .J 1 0 (-2) 1]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .J 6 (-3) 17 (-10), by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem J11 : Packet 11 (aboveJ 11) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have d0 : elem .J 0 1 (-1) 0 ∣ (11 : O .J) :=
    ⟨elem .J (-5) 1 (-1) (-2), by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 0 1 (-1) 0) :=
    lin_prime (n := (-11)) (by decide +kernel) (by norm_num)
  have d1 : elem .J 1 2 0 0 ∣ (11 : O .J) :=
    ⟨elem .J (-1) 2 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .J 1 2 0 0) :=
    quad_prime (p := 11) (by decide +kernel) d1 (2*z .J-1) (-15) 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (⟨elem .J 0 4 0 0, by apply RingOfIntegers.ext; decide +kernel⟩)
  change Packet 11 [elem .J 0 1 (-1) 0, elem .J 1 2 0 0]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,h1,d1⟩
  · exact ⟨elem .J 1254 693 (-407) (-330), by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    exact apart (m := (-11)) (n := 613) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem J19 : Packet 19 (aboveJ 19) := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have d0 : elem .J 19 0 0 0 ∣ (19 : O .J) := by
    exact ⟨1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 19 0 0 0) := by
    rw [show elem .J 19 0 0 0 = (19 : O .J) by apply RingOfIntegers.ext; decide +kernel]
    exact inert (p := 19) .J (ns _ (by decide +kernel) (by decide +kernel))
      (ns _ (by decide +kernel) (by decide +kernel))
  change Packet 19 [elem .J 19 0 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .J 6859 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem J71 : Packet 71 (aboveJ 71) := by
  let _ : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have d0 : elem .J 2 (-1) 0 1 ∣ (71 : O .J) :=
    ⟨elem .J 4 (-10) 15 (-2), by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 2 (-1) 0 1) :=
    lin_prime (n := (-71)) (by decide +kernel) (by norm_num)
  have d1 : elem .J 4 (-1) (-4) 2 ∣ (71 : O .J) :=
    ⟨elem .J 24 11 (-4) 10, by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .J 4 (-1) (-4) 2) :=
    lin_prime (n := (-71)) (by decide +kernel) (by norm_num)
  have d2 : elem .J 2 (-5) 0 0 ∣ (71 : O .J) :=
    ⟨elem .J (-2) (-5) 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  have h2 : Prime (elem .J 2 (-5) 0 0) :=
    quad_prime (p := 71) (by decide +kernel) d2 (2*z .J-1) (-103) 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (⟨elem .J (-4) (-8) 0 0, by apply RingOfIntegers.ext; decide +kernel⟩)
  change Packet 71 [elem .J 2 (-1) 0 1, elem .J 4 (-1) (-4) 2, elem .J 2 (-5) 0 0]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,⟨h1,d1⟩,h2,d2⟩
  · exact ⟨elem .J 65139802 (-37580655) (-53328739) 30780346, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact apart (m := (-71)) (n := (-83)) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact apart (m := (-71)) (n := 3373) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact apart (m := (-71)) (n := 2704) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem J79 : Packet 79 (aboveJ 79) := by
  let _ : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have d0 : elem .J 79 0 0 0 ∣ (79 : O .J) := by
    exact ⟨1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 79 0 0 0) := by
    rw [show elem .J 79 0 0 0 = (79 : O .J) by apply RingOfIntegers.ext; decide +kernel]
    exact inert (p := 79) .J (ns _ (by decide +kernel) (by decide +kernel))
      (ns _ (by decide +kernel) (by decide +kernel))
  change Packet 79 [elem .J 79 0 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .J 493039 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem J797 : Packet 797 (aboveJ 797) := by
  let _ : Fact (Nat.Prime 797) := ⟨by norm_num⟩
  have d0 : elem .J 797 0 0 0 ∣ (797 : O .J) := by
    exact ⟨1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 797 0 0 0) := by
    rw [show elem .J 797 0 0 0 = (797 : O .J) by apply RingOfIntegers.ext; decide +kernel]
    exact inert (p := 797) .J (ns _ (by decide +kernel) (by decide +kernel))
      (ns _ (by decide +kernel) (by decide +kernel))
  change Packet 797 [elem .J 797 0 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .J 506261573 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem J1181 : Packet 1181 (aboveJ 1181) := by
  let _ : Fact (Nat.Prime 1181) := ⟨by norm_num⟩
  have d0 : elem .J 1181 0 0 0 ∣ (1181 : O .J) := by
    exact ⟨1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 1181 0 0 0) := by
    rw [show elem .J 1181 0 0 0 = (1181 : O .J) by apply RingOfIntegers.ext; decide +kernel]
    exact inert (p := 1181) .J (ns _ (by decide +kernel) (by decide +kernel))
      (ns _ (by decide +kernel) (by decide +kernel))
  change Packet 1181 [elem .J 1181 0 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .J 1647212741 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem J3617 : Packet 3617 (aboveJ 3617) := by
  let _ : Fact (Nat.Prime 3617) := ⟨by norm_num⟩
  have d0 : elem .J 3617 0 0 0 ∣ (3617 : O .J) := by
    exact ⟨1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 3617 0 0 0) := by
    rw [show elem .J 3617 0 0 0 = (3617 : O .J) by apply RingOfIntegers.ext; decide +kernel]
    exact inert (p := 3617) .J (ns _ (by decide +kernel) (by decide +kernel))
      (ns _ (by decide +kernel) (by decide +kernel))
  change Packet 3617 [elem .J 3617 0 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .J 47320086113 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem J85121 : Packet 85121 (aboveJ 85121) := by
  let _ : Fact (Nat.Prime 85121) := ⟨by norm_num⟩
  have d0 : elem .J 85121 0 0 0 ∣ (85121 : O .J) := by
    exact ⟨1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .J 85121 0 0 0) := by
    rw [show elem .J 85121 0 0 0 = (85121 : O .J) by apply RingOfIntegers.ext; decide +kernel]
    exact inert (p := 85121) .J (ns _ (by decide +kernel) (by decide +kernel))
      (ns _ (by decide +kernel) (by decide +kernel))
  change Packet 85121 [elem .J 85121 0 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .J 616751410226561 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

end
end Seven.Descent.Global
