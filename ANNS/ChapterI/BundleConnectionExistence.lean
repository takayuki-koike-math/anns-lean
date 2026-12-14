module

public import ANNS.ChapterI.AveragedGauge
public import ANNS.ChapterI.BundleDualConnection

/-! # I.8.22. Existence of the connection matrices on the actual bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.BundleConnection
open ConnectionForms

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

/-- A smooth complex connection in every adapted atlas, constructed from a
subordinate partition by averaging the trivial connections of the frames. -/
def connectionOfPartition
    (P : SmoothPartitionOfUnity A.Index 𝓘(ℝ,E) M univ)
    (hP : P.IsSubordinate (fun i ↦ (A.chart i).source)) : PrimalAtlas A where
  matrix := A.coefficientCover.averagedMatrix P
  smooth := A.coefficientCover.averagedMatrix_smooth P hP
  gauge j k _ hy u := A.coefficientCover.averagedMatrix_gauge P hP j k hy u

variable [T2Space M] [SigmaCompactSpace M]

def smoothConnection : PrimalAtlas A :=
  connectionOfPartition A A.coefficientCover.exists_frame_partition.choose
    A.coefficientCover.exists_frame_partition.choose_spec

theorem admits_connection : Nonempty (PrimalAtlas A) ∧ Nonempty (Atlas A) :=
  ⟨⟨smoothConnection A⟩,⟨dualAtlas A (smoothConnection A)⟩⟩

end ANNS.BundleConnection
