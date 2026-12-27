import Descent.GlobalPrimesJ

namespace Seven.Descent.Global
open NumberField
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def unitsB := [elem .B (-1) 0 0 0, elem .B 2 (-1) 0 0, elem .B (-1) 0 (-1) (-1)]

def aboveB : ℕ → List (O .B)
  | 2 => [elem .B 1 (-1) 0 0]
  | 3 => [elem .B (-2) (-1) 2 1, elem .B 0 0 (-2) (-1)]
  | 11 => [elem .B 1 1 (-2) (-1), elem .B (-1) 0 2 1, elem .B 1 2 0 0]
  | 19 => [elem .B 2 1 0 1, elem .B (-2) (-2) 0 1]
  | 71 => [elem .B 1 0 (-3) (-2), elem .B 2 2 (-3) (-2), elem .B (-1) 0 2 0]
  | 79 => [elem .B 7 0 (-5) 1, elem .B 2 1 5 (-1)]
  | 797 => [elem .B (-10) (-16) 2 7, elem .B (-8) (-9) (-2) (-7)]
  | 1181 => [elem .B 26 1 20 7, elem .B 46 8 (-20) (-7)]
  | 3617 => [elem .B 3617 0 0 0]
  | 85121 => [elem .B 85121 0 0 0]
  | _ => []

theorem B2 : Packet 2 (aboveB 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have d0 : elem .B 1 (-1) 0 0 ∣ (2 : O .B) :=
    ⟨elem .B (-1) (-1) 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B 1 (-1) 0 0) :=
    quad_prime (p := 2) (by decide +kernel) d0 (z .B) 1 1
      (by decide +kernel) (⟨s .B-1, by apply RingOfIntegers.ext; decide +kernel⟩)
  change Packet 2 [elem .B 1 (-1) 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .B 14 (-8) 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem B3 : Packet 3 (aboveB 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have d0 : elem .B (-2) (-1) 2 1 ∣ (3 : O .B) :=
    ⟨elem .B 0 0 0 1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B (-2) (-1) 2 1) :=
    lin_prime (n := (-3)) (by decide +kernel) (by norm_num)
  have d1 : elem .B 0 0 (-2) (-1) ∣ (3 : O .B) :=
    ⟨elem .B 0 1 0 (-1), by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .B 0 0 (-2) (-1)) :=
    lin_prime (n := (-3)) (by decide +kernel) (by norm_num)
  change Packet 3 [elem .B (-2) (-1) 2 1, elem .B 0 0 (-2) (-1)]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,h1,d1⟩
  · exact ⟨elem .B 291 168 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    exact apart (m := (-3)) (n := 1) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem B11 : Packet 11 (aboveB 11) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have d0 : elem .B 1 1 (-2) (-1) ∣ (11 : O .B) :=
    ⟨elem .B (-4) 3 (-1) (-2), by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B 1 1 (-2) (-1)) :=
    lin_prime (n := (-11)) (by decide +kernel) (by norm_num)
  have d1 : elem .B (-1) 0 2 1 ∣ (11 : O .B) :=
    ⟨elem .B (-5) 1 1 2, by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .B (-1) 0 2 1) :=
    lin_prime (n := (-11)) (by decide +kernel) (by norm_num)
  have d2 : elem .B 1 2 0 0 ∣ (11 : O .B) :=
    ⟨elem .B (-1) 2 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  have h2 : Prime (elem .B 1 2 0 0) :=
    quad_prime (p := 11) (by decide +kernel) d2 (2*z .B-1) (-15) 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (⟨elem .B 4 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩)
  change Packet 11 [elem .B 1 1 (-2) (-1), elem .B (-1) 0 2 1, elem .B 1 2 0 0]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,⟨h1,d1⟩,h2,d2⟩
  · exact ⟨elem .B 129107 74536 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact apart (m := (-11)) (n := 9) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact apart (m := (-11)) (n := 213) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact apart (m := (-11)) (n := 213) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem B19 : Packet 19 (aboveB 19) := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have d0 : elem .B 2 1 0 1 ∣ (19 : O .B) :=
    ⟨elem .B 2 2 0 (-1), by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B 2 1 0 1) :=
    quad_prime (p := 19) (by decide +kernel) d0 (s .B) 3 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (by rw [s_sq]; simp)
  have d1 : elem .B (-2) (-2) 0 1 ∣ (19 : O .B) :=
    ⟨elem .B (-2) (-1) 0 (-1), by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .B (-2) (-2) 0 1) :=
    quad_prime (p := 19) (by decide +kernel) d1 (s .B) 3 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (by rw [s_sq]; simp)
  change Packet 19 [elem .B 2 1 0 1, elem .B (-2) (-2) 0 1]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,h1,d1⟩
  · exact ⟨elem .B 6859 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    exact apart (m := 361) (n := (-639)) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem B71 : Packet 71 (aboveB 71) := by
  let _ : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have d0 : elem .B 1 0 (-3) (-2) ∣ (71 : O .B) :=
    ⟨elem .B 26 (-6) (-15) (-2), by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B 1 0 (-3) (-2)) :=
    lin_prime (n := (-71)) (by decide +kernel) (by norm_num)
  have d1 : elem .B 2 2 (-3) (-2) ∣ (71 : O .B) :=
    ⟨elem .B (-11) 8 (-15) (-2), by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .B 2 2 (-3) (-2)) :=
    lin_prime (n := (-71)) (by decide +kernel) (by norm_num)
  have d2 : elem .B (-1) 0 2 0 ∣ (71 : O .B) :=
    ⟨elem .B (-11) (-8) 22 16, by apply RingOfIntegers.ext; decide +kernel⟩
  have h2 : Prime (elem .B (-1) 0 2 0) :=
    lin_prime (n := (-71)) (by decide +kernel) (by norm_num)
  change Packet 71 [elem .B 1 0 (-3) (-2), elem .B 2 2 (-3) (-2), elem .B (-1) 0 2 0]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,⟨h1,d1⟩,h2,d2⟩
  · exact ⟨elem .B 22223 12496 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact apart (m := (-71)) (n := (-3575)) (c := 2) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact apart (m := (-71)) (n := (-363)) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact apart (m := (-71)) (n := (-363)) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem B79 : Packet 79 (aboveB 79) := by
  let _ : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have d0 : elem .B 7 0 (-5) 1 ∣ (79 : O .B) :=
    ⟨elem .B 7 4 7 3, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B 7 0 (-5) 1) :=
    quad_prime (p := 79) (by decide +kernel) d0 (s .B) 3 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (by rw [s_sq]; simp)
  have d1 : elem .B 2 1 5 (-1) ∣ (79 : O .B) :=
    ⟨elem .B 14 7 (-7) (-3), by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .B 2 1 5 (-1)) :=
    quad_prime (p := 79) (by decide +kernel) d1 (s .B) 3 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (by rw [s_sq]; simp)
  change Packet 79 [elem .B 7 0 (-5) 1, elem .B 2 1 5 (-1)]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,h1,d1⟩
  · exact ⟨elem .B 47824783 (-27610184) 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    exact apart (m := 6241) (n := 6084) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem B797 : Packet 797 (aboveB 797) := by
  let _ : Fact (Nat.Prime 797) := ⟨by norm_num⟩
  have d0 : elem .B (-10) (-16) 2 7 ∣ (797 : O .B) :=
    ⟨elem .B (-8) (-9) (-2) (-7), by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B (-10) (-16) 2 7) :=
    quad_prime (p := 797) (by decide +kernel) d0 (s .B) 3 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (by rw [s_sq]; simp)
  have d1 : elem .B (-8) (-9) (-2) (-7) ∣ (797 : O .B) :=
    ⟨elem .B (-10) (-16) 2 7, by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .B (-8) (-9) (-2) (-7)) :=
    quad_prime (p := 797) (by decide +kernel) d1 (s .B) 3 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (by rw [s_sq]; simp)
  change Packet 797 [elem .B (-10) (-16) 2 7, elem .B (-8) (-9) (-2) (-7)]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,h1,d1⟩
  · exact ⟨elem .B 506261573 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    exact apart (m := 635209) (n := 2405601) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem B1181 : Packet 1181 (aboveB 1181) := by
  let _ : Fact (Nat.Prime 1181) := ⟨by norm_num⟩
  have d0 : elem .B 26 1 20 7 ∣ (1181 : O .B) :=
    ⟨elem .B 46 8 (-20) (-7), by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B 26 1 20 7) :=
    quad_prime (p := 1181) (by decide +kernel) d0 (s .B) 3 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (by rw [s_sq]; simp)
  have d1 : elem .B 46 8 (-20) (-7) ∣ (1181 : O .B) :=
    ⟨elem .B 26 1 20 7, by apply RingOfIntegers.ext; decide +kernel⟩
  have h1 : Prime (elem .B 46 8 (-20) (-7)) :=
    quad_prime (p := 1181) (by decide +kernel) d1 (s .B) 3 0
      (from_ns (ns _ (by decide +kernel) (by decide +kernel))) (by rw [s_sq]; simp)
  change Packet 1181 [elem .B 26 1 20 7, elem .B 46 8 (-20) (-7)]
  constructor
  · simp
    exact ⟨⟨h0,d0⟩,h1,d1⟩
  · exact ⟨elem .B 1647212741 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp [List.pairwise_cons]
    exact apart (m := 1394761) (n := 24413481) (c := 1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem B3617 : Packet 3617 (aboveB 3617) := by
  let _ : Fact (Nat.Prime 3617) := ⟨by norm_num⟩
  have d0 : elem .B 3617 0 0 0 ∣ (3617 : O .B) := by
    exact ⟨1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B 3617 0 0 0) := by
    rw [show elem .B 3617 0 0 0 = (3617 : O .B) by apply RingOfIntegers.ext; decide +kernel]
    exact inert (p := 3617) .B (ns _ (by decide +kernel) (by decide +kernel))
      (ns _ (by decide +kernel) (by decide +kernel))
  change Packet 3617 [elem .B 3617 0 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .B 47320086113 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

theorem B85121 : Packet 85121 (aboveB 85121) := by
  let _ : Fact (Nat.Prime 85121) := ⟨by norm_num⟩
  have d0 : elem .B 85121 0 0 0 ∣ (85121 : O .B) := by
    exact ⟨1, by apply RingOfIntegers.ext; decide +kernel⟩
  have h0 : Prime (elem .B 85121 0 0 0) := by
    rw [show elem .B 85121 0 0 0 = (85121 : O .B) by apply RingOfIntegers.ext; decide +kernel]
    exact inert (p := 85121) .B (ns _ (by decide +kernel) (by decide +kernel))
      (ns _ (by decide +kernel) (by decide +kernel))
  change Packet 85121 [elem .B 85121 0 0 0]
  constructor
  · simp
    exact ⟨h0,d0⟩
  · exact ⟨elem .B 616751410226561 0 0 0, by apply RingOfIntegers.ext; decide +kernel⟩
  · simp

end
end Seven.Descent.Global
