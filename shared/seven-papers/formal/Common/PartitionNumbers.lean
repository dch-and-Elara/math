import Common.CountRec

namespace Journal.Forests.Small.Count

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def tG (n : ℕ) : ℕ := (#[
  0xff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff,
  0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55,
  0x9999999999999999999999999999999999999999999999999999999999999999,
  0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff,
  0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555,
  0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff,
  0xcccccccccccccccc3333333333333333cccccccccccccccc3333333333333333,
  0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3,
  0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555,
  0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,
  0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555,
  0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f] : Array ℕ)[n]?.getD 0

theorem tableG : Table G tG := by
  unfold Table Same
  decide +kernel

theorem orderedG : Nat.card (partitions G) = 720 := by
  rw [total _ _ tableG]
  decide +kernel

#print axioms orderedG

def tH (n : ℕ) : ℕ := (#[
  0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff,
  0xcccccccccccccccccccccccccccccccc33333333333333333333333333333333,
  0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55,
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555,
  0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff,
  0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff,
  0x9999999999999999999999999999999999999999999999999999999999999999,
  0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555,
  0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f,
  0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5,
  0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3,
  0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff,
  0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f] : Array ℕ)[n]?.getD 0

theorem tableH : Table H tH := by
  unfold Table Same
  decide +kernel

theorem orderedH : Nat.card (partitions H) = 576 := by
  rw [total _ _ tableH]
  decide +kernel

#print axioms orderedH

end Journal.Forests.Small.Count
