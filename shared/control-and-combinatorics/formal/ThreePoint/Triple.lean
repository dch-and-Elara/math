import ThreePoint.Data
import ThreePoint.Residual
import ThreePoint.Rows0
import ThreePoint.Rows1
import ThreePoint.Rows2
import ThreePoint.Rows3
import ThreePoint.Rows4

namespace Journal.ThreePoint.Data
open Journal.Packed Journal.Packed.Poly

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def tsq := triSq s0 s1 s2 s3 s4
def btr := bp X Y Z
def triCheck := triTest btr tsq shift marginT
theorem exact_triple : certificate triCheck errorT marginT = true := by
  decide +kernel

#print axioms exact_triple

end Journal.ThreePoint.Data
