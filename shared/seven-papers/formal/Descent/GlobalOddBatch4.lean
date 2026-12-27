import Descent.GlobalOddChecks

namespace Seven.Descent.Global

open OddArchive
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem checkB3_2 : extraRow B3_2 = true := by decide +kernel
private theorem checkB3_3 : extraRow B3_3 = true := by decide +kernel
private theorem checkB3_4 : extraRow B3_4 = true := by decide +kernel
private theorem checkB3_5 : extraRow B3_5 = true := by decide +kernel
private theorem checkB3_6 : extraRow B3_6 = true := by decide +kernel
private theorem checkB3_7 : extraRow B3_7 = true := by decide +kernel

theorem okB3 : [B3_2,B3_3,B3_4,B3_5,B3_6,B3_7].all extraRow = true := by
  simp only [List.all_cons,List.all_nil,checkB3_2,checkB3_3,checkB3_4,checkB3_5,checkB3_6,checkB3_7,Bool.and_self]

private theorem checkB4_2 : extraRow B4_2 = true := by decide +kernel
private theorem checkB4_3 : extraRow B4_3 = true := by decide +kernel
private theorem checkB4_4 : extraRow B4_4 = true := by decide +kernel
private theorem checkB4_5 : extraRow B4_5 = true := by decide +kernel
private theorem checkB4_6 : extraRow B4_6 = true := by decide +kernel
private theorem checkB4_7 : extraRow B4_7 = true := by decide +kernel

theorem okB4 : [B4_2,B4_3,B4_4,B4_5,B4_6,B4_7].all extraRow = true := by
  simp only [List.all_cons,List.all_nil,checkB4_2,checkB4_3,checkB4_4,checkB4_5,checkB4_6,checkB4_7,Bool.and_self]

private theorem checkB5_2 : extraRow B5_2 = true := by decide +kernel
private theorem checkB5_3 : extraRow B5_3 = true := by decide +kernel
private theorem checkB5_4 : extraRow B5_4 = true := by decide +kernel
private theorem checkB5_5 : extraRow B5_5 = true := by decide +kernel
private theorem checkB5_6 : extraRow B5_6 = true := by decide +kernel

theorem okB5 : [B5_2,B5_3,B5_4,B5_5,B5_6].all extraRow = true := by
  simp only [List.all_cons,List.all_nil,checkB5_2,checkB5_3,checkB5_4,checkB5_5,checkB5_6,Bool.and_self]


end
end Seven.Descent.Global
