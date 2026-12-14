module

public import ANNS.ChapterI.BundleCurrentPresheaf

/-! Arbitrary-cover gluing and Cech exactness for genuine LF currents. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.Examples.CurrentCechGluing
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) (U : ι → Opens M)

example (q : ℕ) (c : BundleCechCurrents.Cochain C U (q+1))
    (hc : BundleCechCurrents.coboundary C U (q+1) c=0) :
    ∃ b,BundleCechCurrents.coboundary C U q b=c := by
  exact (show c ∈ (BundleCechCurrents.coboundary C U q).range from
    (BundleCechCurrents.row_exact C U (ManifoldCoverPartition.partition (E := E) U) q).symm ▸ hc)

example : BundleOpenCurrent.Current C (NativeCechForms.ambient U) ≃ₗ[ℂ]
    (BundleCechCurrents.coboundary C U 0).ker :=
  BundleCechCurrents.augmentationEquiv C U (ManifoldCoverPartition.partition (E := E) U)

end ANNS.Examples.CurrentCechGluing
