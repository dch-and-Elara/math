import Descent.GlobalOddChecks

namespace Seven.Descent.Global

open OddArchive
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem okB0 : [B0_2,B0_3,B0_4].all extraRow = true := by decide +kernel
theorem okB1 : [B1_2,B1_3,B1_4,B1_5].all extraRow = true := by decide +kernel
theorem okB2 : [B2_2,B2_3,B2_4,B2_5,B2_6].all extraRow = true := by decide +kernel

end
end Seven.Descent.Global
