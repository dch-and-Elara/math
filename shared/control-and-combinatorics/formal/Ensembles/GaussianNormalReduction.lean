import Ensembles.DensityTrace
import Ensembles.NormalBornLocality

/-!
# Normal tensor-product strategies in Gaussian control

The operational density model is NormalDensityPolicy. The Gaussian
finite-dimensional reduction is normalDensityValue_eq_quantumValue.
-/

open Journal.Gaussian

#print axioms NormalDensity.hasSum_trace_product
#print axioms NormalDensity.exists_ensemble
#print axioms NormalDensityPolicy.ofBornKernel
#print axioms NormalDensityPolicy.joint_unique
#print axioms NormalTensorPolicy.finite_rectangle_approx
#print axioms NormalDensityPolicy.exists_finiteQuantumPolicy_cost_lt
#print axioms FiniteQuantumPolicy.toNormalDensityPolicy
#print axioms normalDensityValue_eq_quantumValue
#print axioms normalDensityValue_lt_top
#print axioms normalDensity_real_values_nonnegative_ordered
