import Descent.GlobalOddChecks

namespace Seven.Descent.Global

open OddArchive
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem okJ0 : [J0_2,J0_3,J0_4].all extraRow = true := by decide +kernel
theorem okJ1 : [J1_2,J1_3,J1_4,J1_5].all extraRow = true := by decide +kernel
theorem okJ2 : [J2_2,J2_3,J2_4,J2_5,J2_6].all extraRow = true := by decide +kernel

end
end Seven.Descent.Global
