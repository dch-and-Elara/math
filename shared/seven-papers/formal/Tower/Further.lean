import Tower.Seed

namespace Seven.Tower.Seed
abbrev Sign := Bool × Bool

def bit (a : Bool) : ℤ := if a then 1 else 0
def addSign (g h : Sign) : Sign := (g.1 ^^ h.1, g.2 ^^ h.2)
def eps (g h : Sign) : ℤ × ℤ :=
  (bit g.1 * (1 - bit g.2) * bit h.2, bit g.1 * bit g.2 * bit h.2)

def twist (g : Sign) (y : ℤ × ℤ) : ℤ × ℤ := if g.1 ^^ g.2 then y.swap else y

/-- The two conjugate exponents of the coboundary agree. -/
theorem cochain (g h k : Sign) :
    let e := bit g.1 * (bit h.1 - bit h.2) * bit k.2
    twist g (eps h k) - eps (addSign g h) k + eps g (addSign h k) - eps g h = (e,e) ∧
    bit g.1 * (1 - 2*bit g.2) - bit (g.1 ^^ g.2) = -bit g.2 := by
  revert g h k
  decide

theorem hensel79_data :
    octic 1626 % 79^2 = 0 ∧ octic 1626 % 79^3 ≠ 0 ∧ slope 1626 % 79 ≠ 0 ∧
    denC % 79 = 12 ∧ numC 1626 % 79^2 = 75*79 := by decide

theorem hensel3_data :
    octic 0 % 3 = 0 ∧ octic 0 % 9 ≠ 0 ∧ slope 0 % 3 ≠ 0 ∧
    denL % 27 = 9 ∧ numL 0 % 3 = 1 := by decide

theorem units79 (z : ℤ) (h : z ≡ 1626 [ZMOD 79^2]) :
    numC z ≡ 75*79 [ZMOD 79^2] := by
  apply Int.ModEq.trans (b:=numC 1626)
  · unfold numC
    repeat' first | apply Int.ModEq.add | apply Int.ModEq.mul | apply Int.ModEq.pow | exact h | rfl
  · exact hensel79_data.2.2.2.2

#print axioms cochain
#print axioms hensel79_data
#print axioms hensel3_data
#print axioms units79
end Seven.Tower.Seed
