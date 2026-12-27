import Descent.GlobalOddBatch0
import Descent.GlobalOddBatch1
import Descent.GlobalOddBatch2
import Descent.GlobalOddBatch3
import Descent.GlobalOddBatch4
import Descent.GlobalOddBatch5

namespace Seven.Descent.Global

open OddArchive
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem extra_verified : rows.all extraRow = true := by
  change ([J0_2,J0_3,J0_4] ++
    [J1_2,J1_3,J1_4,J1_5] ++
    [J2_2,J2_3,J2_4,J2_5,J2_6] ++
    [J3_2,J3_3,J3_4,J3_5,J3_6,J3_7] ++
    [J4_2,J4_3,J4_4,J4_5,J4_6,J4_7] ++
    [J5_2,J5_3,J5_4,J5_5,J5_6] ++
    [J6_2,J6_3,J6_4,J6_5,J6_6,J6_7] ++
    [J7_2,J7_3,J7_4,J7_5,J7_6,J7_7,J7_8] ++
    [J8_2,J8_3,J8_4,J8_5,J8_6,J8_7,J8_8,J8_9] ++
    [B0_2,B0_3,B0_4] ++
    [B1_2,B1_3,B1_4,B1_5] ++
    [B2_2,B2_3,B2_4,B2_5,B2_6] ++
    [B3_2,B3_3,B3_4,B3_5,B3_6,B3_7] ++
    [B4_2,B4_3,B4_4,B4_5,B4_6,B4_7] ++
    [B5_2,B5_3,B5_4,B5_5,B5_6] ++
    [B6_2,B6_3,B6_4,B6_5,B6_6,B6_7] ++
    [B7_2,B7_3,B7_4,B7_5,B7_6,B7_7,B7_8] ++
    [B8_2,B8_3,B8_4,B8_5,B8_6,B8_7,B8_8,B8_9]).all extraRow = true
  simp only [List.all_append,okJ0,okJ1,okJ2,okJ3,okJ4,okJ5,okJ6,okJ7,okJ8,okB0,okB1,okB2,okB3,okB4,okB5,okB6,okB7,okB8,Bool.and_self]

theorem covered (c : CheckedRow) (hc : c ∈ rows) : c.place ∈ placesOdd := by
  have hx : rows.map CheckedRow.place = [Jp3,Jp11,Jp71,Jp3,Jp11,Jp71,Jp79,Jp3,Jp11,Jp19,Jp71,Jp85121,Jp3,Jp11,Jp19,Jp71,Jp79,Jp85121,Jp3,Jp11,Jp19,Jp71,Jp79,Jp3617,Jp3,Jp11,Jp71,Jp797,Jp1181,Jp3,Jp11,Jp71,Jp79,Jp797,Jp1181,Jp3,Jp11,Jp19,Jp71,Jp797,Jp1181,Jp85121,Jp3,Jp11,Jp19,Jp71,Jp79,Jp797,Jp1181,Jp85121,Bp3,Bp11,Bp71,Bp3,Bp11,Bp71,Bp79,Bp3,Bp11,Bp19,Bp71,Bp85121,Bp3,Bp11,Bp19,Bp71,Bp79,Bp85121,Bp3,Bp11,Bp19,Bp71,Bp79,Bp3617,Bp3,Bp11,Bp71,Bp797,Bp1181,Bp3,Bp11,Bp71,Bp79,Bp797,Bp1181,Bp3,Bp11,Bp19,Bp71,Bp797,Bp1181,Bp85121,Bp3,Bp11,Bp19,Bp71,Bp79,Bp797,Bp1181,Bp85121] := by rfl
  have hh : c.place ∈ rows.map CheckedRow.place := List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [hx] at hh
  simp only [placesOdd,List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
  tauto

end
end Seven.Descent.Global
