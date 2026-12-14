module

public import ANNS.ChapterI.NormalAtlasChart

/-! # I.8.4. Extending the smooth structure to all normal vectors by dilation -/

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

/-- Chart labels also carry a point for extension outside the image. This works even for
the empty submanifold, where the index type itself is empty. -/
abbrev Label (g : NativeMetric E M)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) := ↥(normalSet g F i) × {c : ℝ // c ≠ 0}

def piece (j : Label g F i) : OpenPartialHomeomorph (normalSet g F i) M :=
  (scaleEquiv j.2.val j.2.property).toOpenPartialHomeomorph.trans (N.toChart j.1)

theorem piece_inverse (j : Label g F i) {m : M} (hm : m ∈ (N.piece j).target) :
    SmoothPair (A:=E) F (Subtype.val ∘ (N.piece j).symm) m := by
  have hs := N.toChart_inverse j.1 hm.1
  have hd := (dilate_smooth j.2.val⁻¹ _).comp m hs.2
  exact ⟨hs.1,hd⟩

theorem changes (j k : Label g F i) :
    ContMDiffOn JM JM ∞ ((N.piece j).symm.trans (N.piece k))
      ((N.piece j).symm.trans (N.piece k)).source := by
  intro m hm
  have hs := N.piece_inverse j hm.1
  have hd := (dilate_smooth k.2.val _).comp m hs.2
  have hu : dilate k.2.val ((N.piece j).symm m).val.2 ∈ expDomain g :=
    N.domain _ hm.2.2
  have he := (exponential_smooth g).contMDiffAt ((domain_open g).mem_nhds hu)
  exact (he.comp m hd).contMDiffWithinAt

def atlasModel : SmoothModels.Presentation (Label g F i) E (normalSet g F i) M where
  piece := N.piece
  covers := by
    intro z
    obtain ⟨c,hc,hz⟩ := N.exists_rescale z
    exact ⟨⟨z,c,hc⟩,mem_univ _,hz⟩
  changes := N.changes


end Neighborhood

end ANNS.NormalTube
