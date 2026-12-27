import Mathlib.Topology.Instances.AddCircle.Defs
import Tower.TopPair
import Characters.Table
import Tower.TransferSeed

namespace Seven.Tower.TopPair
noncomputable section
abbrev QZ := AddCircle (1 : ℚ)

def half : QZ := ((1/2 : ℚ) : QZ)

lemma ord_half : addOrderOf half = 2 := by
  simpa [half] using AddCircle.addOrderOf_period_div (p := (1:ℚ)) (show 0 < (2:ℕ) by decide)

def circle : BinaryValues QZ where
  inc := Plane.cyclic (m := 2) half (ord_half ▸ addOrderOf_nsmul_eq_zero half)
  inj := by
    have hn : half ≠ 0 := by
      intro h
      have ho := ord_half
      rw [h,addOrderOf_zero] at ho
      contradiction
    intro a b h
    rcases Seven.Characters.bit_cases a with rfl|rfl <;>
      rcases Seven.Characters.bit_cases b with rfl|rfl <;> try rfl
    all_goals simp [Plane.cyclic,show (1 : ZMod 2).val=1 by decide,hn,Ne.symm hn] at h ⊢
  hit := by
    intro t h
    obtain ⟨n,hn,rfl⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1:ℚ))
      (show 0 < (2:ℕ) by decide)).mp (show (2:ℕ) • t = 0 by rw [two_smul,h])
    interval_cases n
    · exact ⟨0, by simp⟩
    · exact ⟨1, by norm_num [Plane.cyclic,half,show (1 : ZMod 2).val=1 by decide]⟩

end
#print axioms circle
end Seven.Tower.TopPair
