module

public import ANNS.ChapterI.SmoothBundleExact
public import ANNS.ChapterI.NormalDiffeomorphism
public import ANNS.ChapterI.NormalQuotient

/-! # I.8.4. Tubular neighborhood theorem for arbitrary smooth embeddings. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JY" => 𝓘(ℝ,F)
local notation "JM" => 𝓘(ℝ,E)
local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
local notation "TC" => chartAt (ModelProd E E)

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i) (p : Y)

variable [T2Space M] [SigmaCompactSpace M]

include hi in
/-- The atlas on the orthogonal representatives of the normal quotient induces the
ambient smoothness criterion. On actual open subtypes the exponential map is a
diffeomorphism which agrees with the embedding on the whole zero section. -/
theorem tubular_neighborhood :
    ∃ (g : NativeMetric E M) (N : Neighborhood g F i),
      letI := N.atlasModel.chartedSpace
      IsManifold JM ∞ (normalSet g F i) ∧
      (∀ y,i y ∈ N.imageTube) ∧
      ∃ D : Diffeomorph JM JM ↥N.tube ↥N.imageTube ∞,
        (∀ z,(D z).val=exponential g z.val.val.2) ∧
        ∀ y,(D ⟨zeroSection g F i y,N.contains y⟩).val=i y := by
  obtain ⟨G⟩ := OrthogonalSplitting.tangent_metric_exists (H:=E) (X:=M)
  obtain ⟨N⟩ := neighborhood_exists G hi
  let := N.atlasModel.chartedSpace
  exact ⟨G,N,N.atlasModel.isManifold,N.contains_image,N.diffeo,fun _ ↦ rfl,
    fun y ↦ Neighborhood.on_zero y⟩

include hi in
/-- In particular no closedness hypothesis on the embedded submanifold is needed.
An extension to a total function off the open domain only needs a default point. -/
theorem smooth_retraction (d : Y) :
    ∃ (U : Opens M) (r : M → Y), (∀ y,i y ∈ U) ∧ ContMDiffOn JM JY ∞ r U ∧ LeftInverse r i := by
  obtain ⟨G,N,_⟩ := tubular_neighborhood hi
  let z := zeroSection G F i d
  let r := Prod.fst ∘ Subtype.val ∘ (N.toChart z).symm
  refine ⟨N.imageTube,r,N.contains_image,fun m hm ↦ (N.toChart_inverse z hm).1.contMDiffWithinAt,?_⟩
  intro y
  have he : (N.toChart z).symm (i y) = zeroSection G F i y := by
    have h := (N.toChart z).left_inv (N.contains y)
    rw [show (N.toChart z) (zeroSection G F i y)=i y from Neighborhood.on_zero y] at h
    exact h
  exact congrArg (Prod.fst ∘ Subtype.val) he

end ANNS.NormalTube
