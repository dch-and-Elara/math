import Network.FormatExactSampling
import Network.FormatSignedFloor
import Network.FormatFanoRMS
import Network.FormatTypes
import Network.FormatAtlasPacking
import Network.FormatAtlasSuccess
import Network.FormatMetadataPieces
import Network.FormatMaskLower
import Network.FormatGridFiber
import Network.FormatSaturationDAG
import Network.FormatErrorFloor
import Network.FormatConeCode
import Network.FormatFanoTame
import Network.FormatCurveGrid
import Network.FormatCurveNetwork
import Network.FormatCurveApprox
import Network.FormatTraces
import Network.FormatPureRegion
import Network.FormatPureRMSAffine
import Network.FormatPureRMSZero
import Network.FormatLawStatistics
import Network.FormatCentralAE
import Network.FormatScalarBernoulli

/-! Main import for the 608 formalization. See `Formats.md` for the exact
scope of each result and the geometric inputs kept as theorem parameters. -/

#print axioms Network.format_RMS_rate
#print axioms Network.format_upper_info_dimension
#print axioms Network.format_affine_RMS_rate
#print axioms Network.format_compact_interval_RMS_rate
#print axioms Network.format_ae_interval_converse
#print axioms Network.format_tame_positive_borel
#print axioms Network.format_tame_ae_borel
#print axioms Network.format_relation_definable
#print axioms Network.format_actual_trace_linear
#print axioms Network.format_chart_mask_product
#print axioms Network.format_atlas_index_measurable
#print axioms Network.format_atlas_index_exact
#print axioms Network.format_atlas_ae_exact
#print axioms Network.format_atlas_ae_rate
#print axioms Network.format_atlas_success_rate
#print axioms Network.format_metadata_decoder_piecewise
#print axioms Network.format_atlas_metadata_piecewise
#print axioms Network.format_mask_success_exponential
#print axioms Network.format_mask_ae_width
#print axioms Network.format_semialgebraic_grid_success
#print axioms Network.format_distal_grid_success_lt
#print axioms Network.format_saturation_inverse_point
#print axioms Network.format_acyclic_saturation_measure
#print axioms Network.format_box_limit_feasible
#print axioms Network.format_fixed_family_error_floor
#print axioms Network.format_fano_uniform_RMS
#print axioms Network.format_fano_uniform_cone_RMS
#print axioms Network.format_fano_uniform_tame_width
#print axioms Network.format_fano_uniform_exact_strict
#print axioms Network.format_curve_polynomial_root_count
#print axioms Network.format_curve_product_grid_count
#print axioms Network.format_curve_product_zero
#print axioms Network.format_curve_product_sign_null
#print axioms Network.format_curve_grid_network_bound
#print axioms Network.format_curve_polynomial_code
#print axioms Network.format_curve_polynomial_block_mse
#print axioms Network.format_curve_hausdorff_dimension
#print axioms Network.format_pure_finite_resolution
#print axioms Network.format_pure_interval_digits
#print axioms Network.format_pure_exact_growing_region

#print axioms Network.format_pure_dyadic_achievable
#print axioms Network.format_pure_dyadic_converse_slack
#print axioms Network.format_pure_compact_RMS_region
#print axioms Network.format_pure_compact_interval_RMS_region
#print axioms Network.format_pure_zero_routed_region
#print axioms Network.format_maximal_layers_to_atlas
#print axioms Network.format_mask_pushforward
#print axioms Network.format_law_mask_linear
#print axioms Network.format_law_strong_converse
#print axioms Network.format_strata_closed_rates
#print axioms Network.format_strata_actual_closures
#print axioms Network.format_law_scalar_mean
#print axioms Network.format_central_index_ae
#print axioms Network.format_scalar_law_success_kl
#print axioms Network.format_scalar_law_success_zero