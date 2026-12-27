import Tower.PairingSeedData
import Descent.GlobalLocal

namespace Seven.Tower.Dual
open Seven.Descent Seven.Descent.Global Seven.Mumford Seven.Tower.Pairing
noncomputable section

abbrev E := K .J
abbrev F := K .B

def label (P : MumfordPair) : F := QPoly.eval (Global.theta .B) P.U

/-- Relative norm, followed by either identification of the common quadratic field. -/
def image (c : Bool) (x : F) : E :=
  ⟨⟨x.norm.re,if c then -x.norm.im else x.norm.im⟩,0⟩

def tested (c : Bool) (s : PairSeed) : Bool :=
  let x := image c (label s.left)
  let y := image c (label s.right)
  !(squareTest x || squareTest y || squareTest (x*y))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem checked (c : Bool) (s : PairSeed) : tested c s = true := by
  cases c <;> cases s <;> decide +kernel

theorem away (x : E) (h : squareTest x = false) : cl x ≠ 1 := by
  intro he
  exact Bool.false_ne_true (h.symm.trans (squareTest_of_square x ((cl_eq x).mp he)))

theorem nz (x : E) (h : squareTest x = false) : x ≠ 0 := by
  rintro rfl
  exact away _ h ((cl_eq _).mpr ⟨0,by simp⟩)

def absolute : E →* ℚ :=
  (QuadraticAlgebra.norm (R := ℚ)).comp (QuadraticAlgebra.norm (R := S))

lemma on_image (c : Bool) (x : F) : IsSquare (absolute (image c x)) := by
  refine ⟨(image c x).re.norm,?_⟩
  change (image c x).norm.norm = _
  rw [show (image c x).norm = (image c x).re * (image c x).re by
      simp [image,QuadraticAlgebra.norm],map_mul]

theorem branch (d : ℚ) (hd : d ≠ 0) :
    absolute (algebraMap ℚ E d * Global.theta .J) < 0 := by
  have hh : algebraMap ℚ E d = ⟨⟨d,0⟩,0⟩ := by
    rw [IsScalarTower.algebraMap_apply ℚ S E]; rfl
  rw [map_mul,show absolute (Global.theta .J) = -71 by decide +kernel,hh]
  have eq : absolute ⟨⟨d,0⟩,0⟩ = d^4 := by
    change (⟨⟨d,0⟩,0⟩ : E).norm.norm = _
    simp [QuadraticAlgebra.norm]; ring
  rw [eq]
  exact mul_neg_of_pos_of_neg (by rw [show (4:ℕ) = 2*2 by rfl,pow_mul]; exact pow_pos (sq_pos_of_ne_zero hd) _) (by norm_num)

end
#print axioms checked
#print axioms branch
end Seven.Tower.Dual
