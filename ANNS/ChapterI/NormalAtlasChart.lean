module

public import ANNS.ChapterI.NormalHomothety

/-! # I.8.4. The exponential chart and its ambient smooth inverse -/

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


theorem exists_rescale (z : normalSet g F i) : ∃ c : ℝ, c≠0 ∧ rescale c z ∈ N.source := by
  have hc : Continuous (fun c : ℝ ↦ rescale c z) :=
    (continuous_const.prodMk (continuous_dilate z.val.2)).subtype_mk _
  have hn : rescale 0 z ∈ N.source := by rw [rescale_zero];exact N.contains _
  have he : ∀ᶠ c : ℝ in 𝓝[≠] 0, rescale c z ∈ N.source :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (N.isOpen.mem_nhds hn)
  exact (eventually_mem_nhdsWithin.and he).exists

variable [T2Space M]

def toChart (d : normalSet g F i) : OpenPartialHomeomorph (normalSet g F i) M :=
  inverseChart d N.isOpen N.injective
    ((exponential_smooth g).continuousOn.comp continuous_subtypeVal.snd.continuousOn
      (fun _ h ↦ N.domain _ h)) N.inverse

theorem toChart_inverse (d : normalSet g F i) {m : M} (hm : m ∈ (N.toChart d).target) :
    SmoothPair (A:=E) F (Subtype.val ∘ (N.toChart d).symm) m := by
  obtain ⟨u,hu,hg⟩ := (back_regular d N.isOpen N.injective N.inverse hm).2
  exact ⟨hu.1.congr_of_eventuallyEq (hg.fun_comp Prod.fst),
    hu.2.congr_of_eventuallyEq (hg.fun_comp Prod.snd)⟩


end Neighborhood

end ANNS.NormalTube
