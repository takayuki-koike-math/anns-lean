module

public import ANNS.ChapterIII.SerrePolarCover

/-! # ANNS III.2.132. Lifting through a nonmeagre image. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 290000
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
variable {B : Type} [SeminormedAddCommGroup B] [T2Space B] [NormedSpace ℂ B]

theorem lift_of_nonmeagre (π : E →L[ℂ] B) (a : ¬ IsMeagre (range π)) :
    ∀ K : Set B, TotallyBounded K → ∃ L : Set E, TotallyBounded L ∧ K ⊆ π '' L := by
  let : Module ℝ E := Module.compHom E (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ E :=
    (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
  let : IsScalarTower ℝ ℂ B := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have s := ANNS.FrechetOpen.surjective_of_nonmeagre (π.restrictScalars ℝ) a
  have o := ANNS.FrechetOpen.isOpenMap_of_nonmeagre (π.restrictScalars ℝ) a
  exact fun _ h => lift_totallyBounded π s o h

end ANNS.ChapterIII.SupportDuality

