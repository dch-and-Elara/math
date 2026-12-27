import Descent.GlobalOddChecks

namespace Seven.Descent.Global

open OddArchive
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem okJ3 : [J3_2,J3_3,J3_4,J3_5,J3_6,J3_7].all extraRow = true := by decide +kernel
theorem okJ4 : [J4_2,J4_3,J4_4,J4_5,J4_6,J4_7].all extraRow = true := by decide +kernel
theorem okJ5 : [J5_2,J5_3,J5_4,J5_5,J5_6].all extraRow = true := by decide +kernel

end
end Seven.Descent.Global
