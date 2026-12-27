import Tower.DualLabels

namespace Seven.Tower.Dual
open Seven.Descent Seven.Descent.Global Seven.Tower.Pairing
noncomputable section

def point (d : ℚ) := algebraMap ℚ E d * Global.theta .J

lemma branch_nz {d : ℚ} (hd : d ≠ 0) : point d ≠ 0 := by
  intro h
  have hn : absolute (point d) < 0 := branch _ hd
  rw [h,show absolute 0 = 0 by decide +kernel] at hn
  exact (lt_irrefl _) hn

lemma nonsquare (x : E) (h : absolute x < 0) : cl x ≠ 1 := by
  rw [Ne,cl_eq]
  rintro ⟨y,rfl⟩
  rw [map_mul] at h
  exact h.not_ge (mul_self_nonneg _)

lemma independent {d : ℚ} (hd : d ≠ 0) (x : E)
    (tx : squareTest x = false) (nx : IsSquare (absolute x)) :
    cl x ≠ 1 ∧ cl x ≠ cl (point d) := by
  refine ⟨away x tx,?_⟩
  rw [Ne,← sq_eq,← cl_mul (nz x tx) (branch_nz hd)]
  apply nonsquare
  rw [map_mul]
  apply mul_neg_of_pos_of_neg _ (branch _ hd)
  obtain ⟨u,hu⟩ := nx
  refine lt_of_le_of_ne (hu.symm ▸ mul_self_nonneg u) ?_
  intro hx
  have hz := congrArg absolute (mul_inv_cancel₀ (nz x tx))
  rw [map_mul,← hx,zero_mul,map_one] at hz
  exact zero_ne_one hz

def x (c : Bool) (s : PairSeed) := image c (label s.left)
def y (c : Bool) (s : PairSeed) := image c (label s.right)

def outside (d : ℚ) (u : Sq E) : Prop := u ≠ 1 ∧ u ≠ cl (point d)

theorem images (c : Bool) (s : PairSeed) {d : ℚ} (hd : d ≠ 0) :
    outside d (cl (x c s)) ∧ outside d (cl (y c s)) ∧
      outside d (cl (x c s)*cl (y c s)) := by
  have hh := checked c s
  change (!(squareTest (x c s) || squareTest (y c s) || squareTest (x c s*y c s))) = true at hh
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at hh
  obtain ⟨⟨hx,hy⟩,hz⟩ := hh
  refine ⟨independent hd _ hx (on_image _ _),independent hd _ hy (on_image _ _),?_⟩
  rw [← cl_mul (nz _ hx) (nz _ hy)]
  apply independent hd _ hz
  rw [map_mul]
  exact (on_image _ _).mul (on_image _ _)

end
#print axioms images
end Seven.Tower.Dual
