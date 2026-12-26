import Lenses.GeneralGeometry

namespace Journal.Lenses

noncomputable section

open Set MeasureTheory Journal.KernelBound
open scoped InnerProductSpace

abbrev Space := General.Space 1
abbrev Sphere := General.Sphere 1

abbrev unit_norm := @General.unit_norm 1
abbrev radialCone := @General.radialCone 1
abbrev radialDirection := @General.radialDirection 1
abbrev mem_radialCone := @General.mem_radialCone 1
abbrev radialCone_inter := @General.radialCone_inter 1
abbrev dotCap := @General.dotCap 1
abbrev measurableSet_dotCap := @General.measurableSet_dotCap 1
abbrev mem_dotCapCone := @General.mem_dotCapCone 1
abbrev measurableSet_dotCapCone := @General.measurableSet_dotCapCone 1
abbrev ballMass := General.ballMass 1
abbrev ballMass_pos := @General.ballMass_pos 1
abbrev sphereSurface := General.sphereSurface 1
abbrev sphereProb := General.sphereProb 1
abbrev sphereSurface_real_univ := @General.sphereSurface_real_univ 1
abbrev sphereProb_real_eq := @General.sphereProb_real_eq 1
abbrev frame := @General.frame 1
abbrev frame_one := @General.frame_one 1
abbrev coords := @General.coords 1
abbrev coords_apply := @General.coords_apply 1
abbrev coords_norm_sq := @General.coords_norm_sq 1
abbrev coords_preserving := @General.coords_preserving 1

end
end Journal.Lenses

#print axioms Journal.Lenses.sphereProb_real_eq
#print axioms Journal.Lenses.frame
