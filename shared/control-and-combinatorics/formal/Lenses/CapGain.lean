import Lenses.Geometry
import Lenses.GeneralGain

namespace Journal.Lenses

noncomputable section

abbrev baseDirection := General.baseDirection 1
abbrev capArea := General.capArea 1
abbrev dotCap_equal_area := @General.dotCap_equal_area 1
abbrev capArea_eq_raw := @General.capArea_eq_raw 1
abbrev capArea_mem_Icc := @General.capArea_mem_Icc 1
abbrev capArea_linear_gain := @General.capArea_linear_gain 1
abbrev capArea_pos := @General.capArea_pos 1

end
end Journal.Lenses

#print axioms Journal.Lenses.dotCap_equal_area
#print axioms Journal.Lenses.capArea_linear_gain
