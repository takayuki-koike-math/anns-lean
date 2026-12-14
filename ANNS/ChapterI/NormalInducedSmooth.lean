module

public import ANNS.ChapterI.NormalAtlas

/-! # I.8.4. The rescaled atlas induces precisely the ambient smooth structure. -/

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

namespace Neighborhood

variable {g : NativeMetric E M} (N : Neighborhood g F i)
omit [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]

variable [T2Space M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace A Z]

/-- Both the foot and the actual tangent vector are smooth in the tube atlas. -/
theorem inclusion_smooth : letI := N.atlasModel.chartedSpace
    ∀ z : normalSet g F i, SmoothPair (A:=E) F (Subtype.val : normalSet g F i → _) z := by
  let := N.atlasModel.chartedSpace
  intro z
  obtain ⟨j,hj⟩ := N.atlasModel.covers z
  have hf := (N.atlasModel.smooth_piece j).contMDiffAt ((N.piece j).open_source.mem_nhds hj)
  have hs := N.piece_inverse j ((N.piece j).map_source hj)
  have he : id =ᶠ[𝓝 z] (N.piece j).symm ∘ (N.piece j) := by
    filter_upwards [(N.piece j).open_source.mem_nhds hj] with x hx
    exact ((N.piece j).left_inv hx).symm
  exact ⟨(hs.1.comp z hf).congr_of_eventuallyEq (he.fun_comp (Prod.fst ∘ Subtype.val)),
    (hs.2.comp z hf).congr_of_eventuallyEq (he.fun_comp (Prod.snd ∘ Subtype.val))⟩

theorem smooth_iff (c : Z → normalSet g F i) (z : Z) : letI := N.atlasModel.chartedSpace
    ContMDiffAt 𝓘(ℝ,A) JM ∞ c z ↔ SmoothPair (A:=A) F (Subtype.val ∘ c) z := by
  let := N.atlasModel.chartedSpace
  constructor
  · intro h
    have hs := N.inclusion_smooth (c z)
    exact ⟨hs.1.comp z h,hs.2.comp z h⟩
  intro h
  have hc : ContinuousAt c z := IsInducing.subtypeVal.continuousAt_iff.mpr
    (h.1.continuousAt.prodMk_nhds h.2.continuousAt)
  obtain ⟨j,hj⟩ := N.atlasModel.covers (c z)
  have hd := (dilate_smooth j.2.val _).comp z h.2
  have hu : dilate j.2.val (c z).val.2 ∈ expDomain g := N.domain _ hj.2
  have he := (exponential_smooth g).contMDiffAt ((domain_open g).mem_nhds hu)
  have hi := (N.atlasModel.smooth_inverse j).contMDiffAt
    ((N.piece j).open_target.mem_nhds ((N.piece j).map_source hj))
  apply (hi.comp z (he.comp z hd)).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds ((N.piece j).open_source.mem_nhds hj)] with y hy
  exact ((N.piece j).left_inv hy).symm

end Neighborhood

end ANNS.NormalTube
