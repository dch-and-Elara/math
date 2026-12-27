import Network.FormatRMSRate
import Network.FormatDimension

namespace Network

open Set MeasureTheory

/-- Theorem 1 on a compact scalar law normalized to [0,1]. The entropy
    uses the untruncated floor and the limsup over actual resolutions. -/
theorem format_RMS_rate {s : ℕ} (S : SideInfo s) (hs : 0 < s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    FormatIndexRMSRegion S μ = Ici (formatUpperInfoDimension μ * formatBinaryInf S) := by
  rw [(format_upper_info_dimension μ hμ).1]
  exact format_dyadic_RMS_rate μ hμ hs

#print axioms Network.format_RMS_rate

end Network
