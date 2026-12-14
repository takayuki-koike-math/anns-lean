module

public import ANNS.ChapterI.NormalLocalInverse

/-! # I.8.4. Compatible metrics exist on the manifold and tangent bundle -/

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

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
include E in
theorem base_metrizable : MetrizableSpace M := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  infer_instance

theorem tangent_metrizable : MetrizableSpace (TangentBundle 𝓘(ℝ,E) M) := by
  have : T2Space (TangentBundle 𝓘(ℝ,E) M) := tangent_hausdorff
  have : LocallyCompactSpace (ModelProd E E) := inferInstanceAs (LocallyCompactSpace (E × E))
  have : SecondCountableTopology (ModelProd E E) := inferInstanceAs (SecondCountableTopology (E × E))
  have : LocallyCompactSpace (TangentBundle 𝓘(ℝ,E) M) :=
    ChartedSpace.locallyCompactSpace (ModelProd E E) _
  obtain ⟨s,hsc,hs⟩ : ∃ s, Set.Countable s ∧ ⋃ (x) (_ : x ∈ s), (chartAt E x).source = univ :=
    countable_cover_nhds_of_sigmaCompact fun x : M ↦ chart_source_mem_nhds E x
  have : SecondCountableTopology (TangentBundle 𝓘(ℝ,E) M) := by
    apply ChartedSpace.secondCountable_of_countable_cover (ModelProd E E) _
      (hsc.image (zeroVector (E:=E)))
    apply eq_univ_of_forall
    intro z
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp (hs.symm ▸ (mem_univ z.proj))
    exact mem_iUnion₂.mpr ⟨_,⟨p,hp,rfl⟩,(TangentBundle.mem_chart_source_iff _ _).mpr hz⟩
  infer_instance

end ANNS.NormalTube
