import Descent.GlobalOddChecks

namespace Seven.Descent.Global

open OddArchive
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem checkB6_2 : extraRow B6_2 = true := by decide +kernel
private theorem checkB6_3 : extraRow B6_3 = true := by decide +kernel
private theorem checkB6_4 : extraRow B6_4 = true := by decide +kernel
private theorem checkB6_5 : extraRow B6_5 = true := by decide +kernel
private theorem checkB6_6 : extraRow B6_6 = true := by decide +kernel
private theorem checkB6_7 : extraRow B6_7 = true := by decide +kernel

theorem okB6 : [B6_2,B6_3,B6_4,B6_5,B6_6,B6_7].all extraRow = true := by
  simp only [List.all_cons,List.all_nil,checkB6_2,checkB6_3,checkB6_4,checkB6_5,checkB6_6,checkB6_7,Bool.and_self]

private theorem checkB7_2 : extraRow B7_2 = true := by decide +kernel
private theorem checkB7_3 : extraRow B7_3 = true := by decide +kernel
private theorem checkB7_4 : extraRow B7_4 = true := by decide +kernel
private theorem checkB7_5 : extraRow B7_5 = true := by decide +kernel
private theorem checkB7_6 : extraRow B7_6 = true := by decide +kernel
private theorem checkB7_7 : extraRow B7_7 = true := by decide +kernel
private theorem checkB7_8 : extraRow B7_8 = true := by decide +kernel

theorem okB7 : [B7_2,B7_3,B7_4,B7_5,B7_6,B7_7,B7_8].all extraRow = true := by
  simp only [List.all_cons,List.all_nil,checkB7_2,checkB7_3,checkB7_4,checkB7_5,checkB7_6,checkB7_7,checkB7_8,Bool.and_self]

private theorem checkB8_2 : extraRow B8_2 = true := by decide +kernel
private theorem checkB8_3 : extraRow B8_3 = true := by decide +kernel
private theorem checkB8_4 : extraRow B8_4 = true := by decide +kernel
private theorem checkB8_5 : extraRow B8_5 = true := by decide +kernel
private theorem checkB8_6 : extraRow B8_6 = true := by decide +kernel
private theorem checkB8_7 : extraRow B8_7 = true := by decide +kernel
private theorem checkB8_8 : extraRow B8_8 = true := by decide +kernel
private theorem checkB8_9 : extraRow B8_9 = true := by decide +kernel

theorem okB8 : [B8_2,B8_3,B8_4,B8_5,B8_6,B8_7,B8_8,B8_9].all extraRow = true := by
  simp only [List.all_cons,List.all_nil,checkB8_2,checkB8_3,checkB8_4,checkB8_5,checkB8_6,checkB8_7,checkB8_8,checkB8_9,Bool.and_self]


end
end Seven.Descent.Global
