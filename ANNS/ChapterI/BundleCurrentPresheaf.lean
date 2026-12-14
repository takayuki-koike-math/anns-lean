module

public import ANNS.ChapterI.BundleCechCurrentAugmentation
public import ANNS.ChapterI.LinearOpenPresheafEquiv

/-! # The actual current presheaf has exact augmented Cech rows

Smooth partitions of unity and LF-continuous current gluing supply the
exactness. There is no sheaf or acyclicity assumption in this construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ANNS.BundleOpenCurrent
open NativeCechForms

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) (U : ι → Opens M)

def presheaf : LinearOpenPresheaf M where
  obj W := ModuleCat.of ℂ (Current C W)
  restriction V W h := (restriction C V W h).toLinearMap
  restriction_refl V T := by apply ContinuousLinearMap.ext; intro f; rfl
  restriction_comp V W X hVW hWX T := by apply ContinuousLinearMap.ext; intro f; rfl

theorem presheaf_coboundary (q : ℕ) :
    (presheaf C).coboundary U q=BundleCechCurrents.coboundary C U q := by
  apply LinearMap.ext
  intro c
  funext t
  exact (LinearOpenPresheaf.coboundary_apply (presheaf C) U q c t).trans
    (BundleCechCurrents.coboundary_apply C U q c t).symm

theorem presheaf_augmentation : (presheaf C).augmentation U=BundleCechCurrents.augmentation C U := rfl

variable [T2Space M] (P : ManifoldCoverPartition.Partition (E := E) U)

include P in
theorem presheaf_rows : (presheaf C).RowsExact U := by
  intro q c hc
  rw [presheaf_coboundary] at hc
  obtain ⟨b,hb⟩ := (show c ∈ (BundleCechCurrents.coboundary C U q).range from
    (BundleCechCurrents.row_exact C U P q).symm ▸ hc)
  exact ⟨b,by rw [presheaf_coboundary]; exact hb⟩

include P in
theorem presheaf_augmentationExact : (presheaf C).AugmentationExact U := by
  constructor
  · exact BundleCechCurrents.augmentation_injective C U P
  · rw [presheaf_augmentation,presheaf_coboundary]
    exact BundleCechCurrents.augmentation_range C U P

end ANNS.BundleOpenCurrent
