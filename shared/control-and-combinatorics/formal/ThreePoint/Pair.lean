import ThreePoint.Data

namespace Journal.ThreePoint.Data
open Journal.Packed Journal.Packed.Poly

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem exact_pair : certificate (pairTest pp (bp X X (c 1))
    (pairSq a0 a1) pAtOne shift marginP) errorP marginP = true := by
  decide +kernel

#print axioms exact_pair

end Journal.ThreePoint.Data
