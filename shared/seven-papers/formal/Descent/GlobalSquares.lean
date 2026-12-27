import Descent.GlobalPrimesB

namespace Seven.Descent.Global

open NumberField
noncomputable section

def rootsQ (x : ℚ) := [Rat.sqrt x,-Rat.sqrt x]

theorem rootsQ_mem (q : ℚ) : q ∈ rootsQ (q*q) := by
  simp only [rootsQ,Rat.sqrt_eq,List.mem_cons,List.not_mem_nil,or_false]
  rcases le_total 0 q with h|h
  · left; rw [abs_of_nonneg h]
  · right; rw [abs_of_nonpos h,neg_neg]

def rootsS (x : S) : List S :=
  (rootsQ x.norm).flatMap fun n =>
    (rootsQ ((x.re+n)/2)).flatMap fun r =>
      (rootsQ ((x.re-n)/6)).map fun i => ⟨r,i⟩

theorem rootsS_mem (q : S) : q ∈ rootsS (q*q) := by
  have h : ((q*q).re+q.norm)/2 = q.re*q.re := by
    simp [QuadraticAlgebra.norm]
  have h' : ((q*q).re-q.norm)/6 = q.im*q.im := by
    simp [QuadraticAlgebra.norm]; ring
  rw [rootsS, map_mul]
  exact List.mem_flatMap.mpr ⟨q.norm,rootsQ_mem _,List.mem_flatMap.mpr
    ⟨q.re,by rw [h]; exact rootsQ_mem _,List.mem_map.mpr
      ⟨q.im,by rw [h']; exact rootsQ_mem _,rfl⟩⟩⟩

def checkS (x : S) := (rootsS x).any (fun r => decide (r*r = x))

theorem checkS_sq (y : S) : checkS (y*y) = true :=
  List.any_eq_true.mpr ⟨y,rootsS_mem _,by simp⟩

variable {a : Side}

def squareTest (x : K a) := (rootsS x.norm).any fun n =>
  decide (n*n = x.norm) && checkS (x.trace+2*n) &&
    checkS ((1+4*delta a)*(x.trace-2*n))

theorem squareTest_of_square (x : K a) (hx : IsSquare x) : squareTest x = true := by
  obtain ⟨y,rfl⟩ := hx
  refine List.any_eq_true.mpr ⟨y.norm, by rw [map_mul]; exact rootsS_mem _, ?_⟩
  have h : (y*y).trace + 2*y.norm = y.trace*y.trace := by
    simp [QuadraticAlgebra.trace_def,QuadraticAlgebra.norm]; ring
  have h' : (1+4*delta a)*((y*y).trace-2*y.norm) =
      ((1+4*delta a)*y.im)*((1+4*delta a)*y.im) := by
    simp [QuadraticAlgebra.trace_def,QuadraticAlgebra.norm]; ring
  simp only [map_mul,h,h',checkS_sq,decide_eq_true_eq,Bool.and_eq_true,and_true]

def products {M : Type*} [Monoid M] : List M → List M
  | [] => [1]
  | x::xs => products xs ++ (products xs).map (x * ·)

def independentTest : List (K a) → Bool
  | [] => true
  | x::xs => (products xs).all (fun t => !squareTest (x*t)) && independentTest xs

def units : (a : Side) → List (O a)
  | .J => unitsJ
  | .B => unitsB

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unit_independent (a : Side) : independentTest ((units a).map (fun x : O a => (x : K a))) = true := by
  cases a <;> decide +kernel

end
end Seven.Descent.Global
