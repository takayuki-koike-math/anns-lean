module

public import ANNS.ChapterI.CohomologyHausdorffRange

/-! # ANNS I.8.50: the duality theorem for actual Frechet complexes

The hypothesis is Hausdorffness of the next kernel/image cohomology, as in
the source. Closed range and openness are proved from that hypothesis.
Finite-dimensional next cohomology suffices without a Hausdorff input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.TopologicalCohomology

variable {A B C D : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
    [PolynormableSpace ℂ B] [CompleteSpace B] [FirstCountableTopology B]
    [Module ℝ B] [IsScalarTower ℝ ℂ B] [ContinuousSMul ℝ B]
    [AddCommGroup C] [Module ℂ C] [UniformSpace C] [IsUniformAddGroup C]
    [PolynormableSpace ℂ C] [ContinuousSMul ℂ C] [T2Space C]
    [CompleteSpace C] [FirstCountableTopology C] [Module ℝ C] [IsScalarTower ℝ ℂ C]
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D] [T2Space D]
    (f : A →L[ℂ] B) (g : B →L[ℂ] C) (h : C →L[ℂ] D)
    (hfg : g.comp f=0) (hgh : h.comp g=0)

instance instFrechetCohomologyDuality1 : AddCommGroup (dualCycles f) := (dualCycles f).addCommGroup
instance instFrechetCohomologyDuality2 : Module ℂ (dualCycles f) := (dualCycles f).module

theorem iota_bijective_of_next_hausdorff [T2Space (Cohomology g h hgh)] :
    Bijective (iota f g hfg) := by
  have hc := range_closed_of_hausdorff g h hgh
  let : CompleteSpace g.range := hc.completeSpace_coe
  let : FirstCountableTopology g.range :=
    Topology.IsInducing.firstCountableTopology (f := g.range.subtype) .subtypeVal
  exact iota_bijective_frechet f g hfg

def dualityEquiv [T2Space (Cohomology g h hgh)] :
    DualCohomology f g hfg ≃ₗ[ℂ] StrongDual ℂ (Cohomology f g hfg) :=
  LinearEquiv.ofBijective (iota f g hfg) (iota_bijective_of_next_hausdorff f g h hfg hgh)

theorem dualityEquiv_apply [T2Space (Cohomology g h hgh)] (z : DualCohomology f g hfg) :
    dualityEquiv f g h hfg hgh z=iota f g hfg z := rfl

theorem iota_bijective_of_next_finite [FiniteDimensional ℂ (Cohomology g h hgh)] :
    Bijective (iota f g hfg) := by
  let : T2Space (Cohomology g h hgh) := finite_cohomology_t2 g h hgh
  exact iota_bijective_of_next_hausdorff f g h hfg hgh

def finiteNextDualityEquiv [FiniteDimensional ℂ (Cohomology g h hgh)] :
    DualCohomology f g hfg ≃ₗ[ℂ] StrongDual ℂ (Cohomology f g hfg) :=
  LinearEquiv.ofBijective (iota f g hfg) (iota_bijective_of_next_finite f g h hfg hgh)

theorem finiteNextDualityEquiv_apply [FiniteDimensional ℂ (Cohomology g h hgh)]
    (z : DualCohomology f g hfg) : finiteNextDualityEquiv f g h hfg hgh z=iota f g hfg z := rfl

end ANNS.TopologicalCohomology
