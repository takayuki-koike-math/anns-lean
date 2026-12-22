module

public import ANNSUedaBridge.CompactCycles

/-! # ANNS IV.2.27. Baire property and a continuity test on the cocycle subspace. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open scoped Manifold ContDiff
open Functions
variable {X : Type} [TopologicalSpace X] {C : Set X}

variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
namespace Panels
variable (D : Panels C)

scoped instance cycle_add : AddCommGroup D.cycles :=
  Submodule.addCommGroup (R := ℂ) (M := D.Edges) D.cycles

scoped instance cycle_group : IsUniformAddGroup D.cycles :=
  (Submodule.toAddSubgroup (R := ℂ) (M := D.Edges) D.cycles).isUniformAddGroup

scoped instance cycle_real : ContinuousSMul ℝ D.cycles :=
  IsScalarTower.continuousSMul ℂ

scoped instance cycle_convex : LocallyConvexSpace ℝ D.cycles :=
  inferInstanceAs (LocallyConvexSpace ℝ (D.cycles.restrictScalars ℝ))

variable [T2Space X]

scoped instance cycle_complete : CompleteSpace D.cycles :=
  D.cycles_closed.completeSpace_coe

scoped instance cycle_countable : FirstCountableTopology D.cycles :=
  IsInducing.firstCountableTopology (f := D.cycles.subtype) .subtypeVal

scoped instance cycle_baire : BaireSpace D.cycles := by
  let _ : (uniformity D.cycles).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

theorem criterion {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [FiniteDimensional ℂ F]
    {ι : Type*} [Countable ι] (f : D.cycles →ₗ[ℂ] F) (s : ι → Set D.cycles)
    (hp : ∀ i, Presented D.cycles (s i)) (he : ∀ x, f x = 0 ↔ ∃ i,x ∈ s i) :
    Continuous f :=
  continuous_of_countable_images f s hp he

end Panels

end
end ANNS.ChapterIV.JetTopology
