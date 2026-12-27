import Descent.GlobalOddChecks

namespace Seven.Descent.Global

open OddArchive
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem okJ6 : [J6_2,J6_3,J6_4,J6_5,J6_6,J6_7].all extraRow = true := by decide +kernel
theorem okJ7 : [J7_2,J7_3,J7_4,J7_5,J7_6,J7_7,J7_8].all extraRow = true := by decide +kernel
theorem okJ8 : [J8_2,J8_3,J8_4,J8_5,J8_6,J8_7,J8_8,J8_9].all extraRow = true := by decide +kernel

end
end Seven.Descent.Global
