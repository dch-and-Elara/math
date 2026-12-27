import Tower.DualLabels
import Tower.DetectColumns

namespace Seven.Tower.Dual
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive Seven.Mumford
open Seven.Tower.Detection (Column)
noncomputable section

lemma square_adjust {x y z : F} (hx : x ≠ 0) (hz : z ≠ 0) (h : y = x*(z*z)) :
    cl x = cl y := by
  rw [h,cl_mul hx (mul_ne_zero hz hz),cl_mul hz hz,sq_id,mul_one]

def elemB1 (i : Fin 14) : F := (input B1)[i]
def elemB2 (i : Fin 15) : F := (input B2)[i]
def elemB3 (i : Fin 17) : F := (input B3)[i]
def elemB4 (i : Fin 17) : F := (input B4)[i]

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

theorem B1_P4 : Column B1 (label P4) := by
  refine ⟨fun i => decide (i.val = 1 ∨ i.val = 4),by decide +kernel,?_⟩
  change ((1 : Sq F) * (cl (L:=F) (elemB1 1) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB1 4) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (1 : Sq F))))))))))))))) = cl (L:=F) (label P4)
  simp only [one_mul,mul_one]
  have h1 : (elemB1 1) ≠ 0 := by decide +kernel
  have h4 : (elemB1 4) ≠ 0 := by decide +kernel
  rw [← cl_mul h1 h4]
  exact square_adjust (x:=((elemB1 1)*(elemB1 4))) (z:=(⟨⟨0,4⟩,⟨12,8⟩⟩ : F)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem B1_P2 : Column B1 (label P2) := by
  refine ⟨fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 13),by decide +kernel,?_⟩
  change (cl (L:=F) (elemB1 0) * (cl (L:=F) (elemB1 1) * (cl (L:=F) (elemB1 2) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB1 13) * (1 : Sq F))))))))))))))) = cl (L:=F) (label P2)
  simp only [one_mul,mul_one]
  have h0 : (elemB1 0) ≠ 0 := by decide +kernel
  have h1 : (elemB1 1) ≠ 0 := by decide +kernel
  have h2 : (elemB1 2) ≠ 0 := by decide +kernel
  have h13 : (elemB1 13) ≠ 0 := by decide +kernel
  rw [← cl_mul h2 h13]
  rw [← cl_mul h1 (mul_ne_zero h2 h13)]
  rw [← cl_mul h0 (mul_ne_zero h1 (mul_ne_zero h2 h13))]
  exact square_adjust (x:=((elemB1 0)*((elemB1 1)*((elemB1 2)*(elemB1 13))))) (z:=(⟨⟨0,0⟩,⟨3,2⟩⟩ : F)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem B2_P1 : Column B2 (label P1) := by
  refine ⟨fun i => decide (i.val = 1 ∨ i.val = 9),by decide +kernel,?_⟩
  change ((1 : Sq F) * (cl (L:=F) (elemB2 1) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB2 9) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (1 : Sq F)))))))))))))))) = cl (L:=F) (label P1)
  simp only [one_mul,mul_one]
  have h1 : (elemB2 1) ≠ 0 := by decide +kernel
  have h9 : (elemB2 9) ≠ 0 := by decide +kernel
  rw [← cl_mul h1 h9]
  exact square_adjust (x:=((elemB2 1)*(elemB2 9))) (z:=(⟨⟨12/5,12/5⟩,⟨48/5,28/5⟩⟩ : F)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem B2_P3 : Column B2 (label P3) := by
  refine ⟨fun i => decide (i.val = 2 ∨ i.val = 7 ∨ i.val = 10),by decide +kernel,?_⟩
  change ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB2 2) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB2 7) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB2 10) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (1 : Sq F)))))))))))))))) = cl (L:=F) (label P3)
  simp only [one_mul,mul_one]
  have h2 : (elemB2 2) ≠ 0 := by decide +kernel
  have h7 : (elemB2 7) ≠ 0 := by decide +kernel
  have h10 : (elemB2 10) ≠ 0 := by decide +kernel
  rw [← cl_mul h7 h10]
  rw [← cl_mul h2 (mul_ne_zero h7 h10)]
  exact square_adjust (x:=((elemB2 2)*((elemB2 7)*(elemB2 10)))) (z:=(⟨⟨4,0⟩,⟨0,0⟩⟩ : F)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem B3_P1 : Column B3 (label P1) := by
  refine ⟨fun i => decide (i.val = 1 ∨ i.val = 9),by decide +kernel,?_⟩
  change ((1 : Sq F) * (cl (L:=F) (elemB3 1) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB3 9) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (1 : Sq F)))))))))))))))))) = cl (L:=F) (label P1)
  simp only [one_mul,mul_one]
  have h1 : (elemB3 1) ≠ 0 := by decide +kernel
  have h9 : (elemB3 9) ≠ 0 := by decide +kernel
  rw [← cl_mul h1 h9]
  exact square_adjust (x:=((elemB3 1)*(elemB3 9))) (z:=(⟨⟨12/5,12/5⟩,⟨48/5,28/5⟩⟩ : F)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem B3_P2 : Column B3 (label P2) := by
  refine ⟨fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 15),by decide +kernel,?_⟩
  change (cl (L:=F) (elemB3 0) * (cl (L:=F) (elemB3 1) * (cl (L:=F) (elemB3 2) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB3 15) * ((1 : Sq F) * (1 : Sq F)))))))))))))))))) = cl (L:=F) (label P2)
  simp only [one_mul,mul_one]
  have h0 : (elemB3 0) ≠ 0 := by decide +kernel
  have h1 : (elemB3 1) ≠ 0 := by decide +kernel
  have h2 : (elemB3 2) ≠ 0 := by decide +kernel
  have h15 : (elemB3 15) ≠ 0 := by decide +kernel
  rw [← cl_mul h2 h15]
  rw [← cl_mul h1 (mul_ne_zero h2 h15)]
  rw [← cl_mul h0 (mul_ne_zero h1 (mul_ne_zero h2 h15))]
  exact square_adjust (x:=((elemB3 0)*((elemB3 1)*((elemB3 2)*(elemB3 15))))) (z:=(⟨⟨0,0⟩,⟨3,2⟩⟩ : F)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem B4_P1 : Column B4 (label P1) := by
  refine ⟨fun i => decide (i.val = 1 ∨ i.val = 9),by decide +kernel,?_⟩
  change ((1 : Sq F) * (cl (L:=F) (elemB4 1) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB4 9) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (1 : Sq F)))))))))))))))))) = cl (L:=F) (label P1)
  simp only [one_mul,mul_one]
  have h1 : (elemB4 1) ≠ 0 := by decide +kernel
  have h9 : (elemB4 9) ≠ 0 := by decide +kernel
  rw [← cl_mul h1 h9]
  exact square_adjust (x:=((elemB4 1)*(elemB4 9))) (z:=(⟨⟨12/5,12/5⟩,⟨48/5,28/5⟩⟩ : F)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem B4_P2 : Column B4 (label P2) := by
  refine ⟨fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 15),by decide +kernel,?_⟩
  change (cl (L:=F) (elemB4 0) * (cl (L:=F) (elemB4 1) * (cl (L:=F) (elemB4 2) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * ((1 : Sq F) * (cl (L:=F) (elemB4 15) * ((1 : Sq F) * (1 : Sq F)))))))))))))))))) = cl (L:=F) (label P2)
  simp only [one_mul,mul_one]
  have h0 : (elemB4 0) ≠ 0 := by decide +kernel
  have h1 : (elemB4 1) ≠ 0 := by decide +kernel
  have h2 : (elemB4 2) ≠ 0 := by decide +kernel
  have h15 : (elemB4 15) ≠ 0 := by decide +kernel
  rw [← cl_mul h2 h15]
  rw [← cl_mul h1 (mul_ne_zero h2 h15)]
  rw [← cl_mul h0 (mul_ne_zero h1 (mul_ne_zero h2 h15))]
  exact square_adjust (x:=((elemB4 0)*((elemB4 1)*((elemB4 2)*(elemB4 15))))) (z:=(⟨⟨0,0⟩,⟨3,2⟩⟩ : F)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end
#print axioms B1_P2
#print axioms B2_P3
#print axioms B3_P2
#print axioms B4_P1
end Seven.Tower.Dual
