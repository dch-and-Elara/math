import Complete
import AllPolicies.Values
import AxisGain.NonTensorization
import Ensembles.GaussianNormalReduction
import ExtendEars.Assembly
import Gaussian.AuditImports
import HigherNS.Theorem2
import Partition.Classical
import PlanarNS.Comparison
import QuantumGeometry.TestInputs
import Replacement.Limit
import SourceBins.Testing
import SteeringGain.Lower
import Threshold.Axioms

/-! Main results of all three papers and selected proof dependencies. -/

#print axioms Journal.Gaussian.cell_objective_strict
#print axioms Journal.Gaussian.real_values_nonnegative_ordered
#print axioms Journal.Gaussian.fixedFive_implies_strict
#print axioms Journal.Gaussian.trichotomy_from_model_estimates

#print axioms Journal.KernelBound.spherical_lemma3_strict
#print axioms Journal.Shorting.common_projected_caps
#print axioms Journal.Gaussian.FiniteQuantumPolicy.joint_eq_constructed
#print axioms Journal.Gaussian.unitVector_finite_local_expectation_approx


#print axioms Journal.Gaussian.randomizedValue_eq
#print axioms Journal.Gaussian.senderImprovement_limit
#print axioms Journal.Receiver.witness_admissible
#print axioms Journal.Receiver.witness_effort_gain
#print axioms Journal.Gaussian.fixedFive_realised_gain
#print axioms Journal.Gaussian.quantumGain_gt_twentyFour
#print axioms Journal.Gaussian.physical_quantumGain_lower
#print axioms Journal.Gaussian.normalDensityValue_eq_quantumValue
#print axioms Journal.Gaussian.fixedFive_of_converses
#print axioms Journal.Gaussian.kissing_number_four
#print axioms Journal.Gaussian.physical_sphericalCodeNumber_four
#print axioms Journal.Gaussian.fixedFive_beats_code
#print axioms Journal.Gaussian.classicalGainLower
#print axioms Journal.Gaussian.planarCodeNumber
#print axioms Journal.Gaussian.nonsignalingGainLower
#print axioms Journal.Gaussian.nonsignaling_above_ratio
#print axioms Journal.Gaussian.fixedFive_of_two_upper_bounds
#print axioms Journal.Gaussian.comparison_uniform
#print axioms Journal.Gaussian.fixedFive_of_bounded_upper
#print axioms Journal.Gaussian.near_bounds
#print axioms Journal.Gaussian.near_power_lower
#print axioms Journal.Coarse.policyCost_coarse_uniform
#print axioms Journal.Gaussian.compact_exclusion
#print axioms Journal.Gaussian.integrated_subcritical_loss
#print axioms Journal.Gaussian.comparison_retains
#print axioms Journal.Gaussian.correction_small
#print axioms Journal.Gaussian.near_mass_sandwich
#print axioms Journal.Gaussian.near_power_error
#print axioms Journal.SteeringGain.quantum_gain_lower
#print axioms Journal.SteeringGain.quantum_gain_liminf
#print axioms Journal.SteeringGain.normal_quantum_gain_liminf
#print axioms Journal.Gaussian.physical_retention
#print axioms Journal.Gaussian.outer_correction
#print axioms Journal.Gaussian.near_bad_sender_mass
#print axioms Journal.Profitable.eventually_exceptional_source_square_le
#print axioms Journal.Gaussian.physical_reduction
#print axioms Journal.Gaussian.classicalFirstGain
#print axioms Journal.Gaussian.fixedFive_strict_advantage
#print axioms Journal.Gaussian.strict_advantage_values
#print axioms Journal.Gaussian.fixedFive_of_quantum_upper
#print axioms Journal.QuantumOrder.matrix_cost
#print axioms Journal.QuantumOrder.reduce_matrix
#print axioms Journal.QuantumOrder.eventually_lossBound
#print axioms Journal.QuantumCaps.sector_caps
#print axioms Journal.QuantumCaps.sector_lift
#print axioms Journal.AxisGain.randomizedValue_lt_mul_one
#print axioms Journal.AxisGain.randomizedGain_ratio_tendsto
#print axioms Journal.ExactSteering.higher_exactBound_same_dimension
#print axioms Journal.QuantumTest.retained_bin_test_error_le_rareMassScale_rpow
#print axioms Journal.Gaussian.exact_quantum_converse
#print axioms Journal.Gaussian.quantumGainUpper
#print axioms Journal.Gaussian.planarQuantumFirstGain
#print axioms Journal.Gaussian.gaussianTrichotomyFixedFive
#print axioms Journal.Gaussian.gaussianTrichotomy
#print axioms Journal.QuantumCost.paid_readout
#print axioms Journal.QuantumCost.weighted_near
#print axioms Journal.AllPolicies.gaussianPhysicalTrichotomy_allPolicies
#print axioms Journal.HigherNS.theorem2_higher_nonsignaling
#print axioms Journal.PlanarNS.eventually_nonsignalingValue_lt_quantumValue
#print axioms Journal.Gaussian.gaussianTrichotomyFixedPureFive
#print axioms Journal.Gaussian.gaussianPhysicalTrichotomy
