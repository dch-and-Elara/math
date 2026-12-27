import Tower.Plane

namespace Seven.Tower.Dual
noncomputable section

abbrev Bit := ZMod 2
abbrev Pair := Bit × Bit
abbrev Signs := Pair × Pair

def sums : Signs →+ Pair where
  toFun v := (v.1.1+v.1.2,v.2.1+v.2.2)
  map_zero' := by simp
  map_add' := by intros; simp; abel_nf; trivial

def diag (p : Pair) : Signs := ((p.1,p.1),(p.2,p.2))
def switch (c : Bool) (p : Pair) : Pair := if c then p.swap else p
def lift (p : Pair) : Signs := ((p.1,0),(p.2,0))
def i1 : Signs := lift (1,0)
def i2 : Signs := lift (0,1)

lemma alternatives : ∀ v : Signs, sums v = 0 → v ≠ v.swap →
    v = diag (1,0) ∨ v = diag (0,1) := by decide +kernel

lemma formula : ∀ (v : Signs) (c : Bool), ∀ p : Pair,
    v = diag (switch c (1,0)) →
    p.1.val • v + p.2.val • v.swap = diag (switch c p) := by decide +kernel

lemma split_lift : ∀ p : Pair, lift p = p.1.val • i1 + p.2.val • i2 := by decide +kernel

/-- In the two quartic branch coordinates of the Richelot partition the
kernel is precisely the duplicated vectors, and the image consists of
duplicated vectors. The Galois element interchanging the quadratic blocks
may permute roots within each pair. Only its action modulo the kernel
and on the image enters the formula. -/
theorem richelot (f : Signs →+ Signs)
    (ker : ∀ v, f v = 0 ↔ sums v = 0) (im : ∀ v, sums (f v) = 0)
    (gal : f i2 = (f i1).swap) :
    ∃ c : Bool, ∀ z, f z = diag (switch c (sums z)) := by
  have nz : f i1 ≠ (f i1).swap := by
    rw [← gal]
    intro e
    have h : f (i1-i2) = 0 := by rw [map_sub,e,sub_self]
    exact (show sums (i1-i2) ≠ 0 by decide +kernel) ((ker _).mp h)
  have h : ∃ c, f i1 = diag (switch c (1,0)) := by
    rcases alternatives _ (im i1) nz with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun z => ?_⟩
  have e : f z = f (lift (sums z)) := by
    rw [← sub_eq_zero,← map_sub,ker,map_sub]
    simp [sums,lift]
  rw [e,split_lift,map_add,map_nsmul,map_nsmul,gal]
  exact formula _ c _ hc

end
#print axioms richelot
end Seven.Tower.Dual
