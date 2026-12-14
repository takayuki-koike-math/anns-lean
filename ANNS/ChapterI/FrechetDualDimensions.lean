module

public import ANNS.ChapterI.FrechetCohomologyDuality
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The finite-dimensional conclusion of ANNS I.8.50

Both Hausdorff properties follow from finite-dimensional cohomology.
The continuous dual then agrees with the algebraic dual, giving the exact
dimension equality, not merely an injection or an inequality.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.TopologicalCohomology

variable {A B C D : Type*}
    [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
    [PolynormableSpace ℂ A] [CompleteSpace A] [FirstCountableTopology A]
    [Module ℝ A] [IsScalarTower ℝ ℂ A] [ContinuousSMul ℝ A]
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
    [PolynormableSpace ℂ B] [ContinuousSMul ℂ B] [T2Space B]
    [CompleteSpace B] [FirstCountableTopology B]
    [Module ℝ B] [IsScalarTower ℝ ℂ B] [ContinuousSMul ℝ B]
    [AddCommGroup C] [Module ℂ C] [UniformSpace C] [IsUniformAddGroup C]
    [PolynormableSpace ℂ C] [ContinuousSMul ℂ C] [T2Space C]
    [CompleteSpace C] [FirstCountableTopology C] [Module ℝ C] [IsScalarTower ℝ ℂ C]
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D] [T2Space D]
    (f : A →L[ℂ] B) (g : B →L[ℂ] C) (h : C →L[ℂ] D)
    (hfg : g.comp f=0) (hgh : h.comp g=0)
    [FiniteDimensional ℂ (Cohomology f g hfg)] [FiniteDimensional ℂ (Cohomology g h hgh)]

def finiteAlgebraicDualEquiv : DualCohomology f g hfg ≃ₗ[ℂ] Module.Dual ℂ (Cohomology f g hfg) := by
  let : T2Space (Cohomology f g hfg) := finite_cohomology_t2 f g hfg
  exact (finiteNextDualityEquiv f g h hfg hgh).trans LinearMap.toContinuousLinearMap.symm

include h hgh in
theorem dual_cohomology_finiteDimensional : FiniteDimensional ℂ (DualCohomology f g hfg) :=
  (finiteAlgebraicDualEquiv f g h hfg hgh).symm.finiteDimensional

include h hgh in
theorem dual_cohomology_finrank :
    Module.finrank ℂ (DualCohomology f g hfg)=Module.finrank ℂ (Cohomology f g hfg) := by
  rw [(finiteAlgebraicDualEquiv f g h hfg hgh).finrank_eq]
  exact Subspace.dual_finrank_eq

end ANNS.TopologicalCohomology
