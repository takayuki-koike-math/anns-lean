module

public import ANNS.ChapterIII.RealComplexStructure

/-! # ANNS III.2. Smoothness of J as a map of the real tangent bundle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

open Bundle Complex

def Jmap (h : A.Pure n) :
    letI := h.charted
    TangentBundle 𝓘(ℝ,H n) X → TangentBundle 𝓘(ℝ,H n) X :=
  letI := h.charted
  fun z ↦ ⟨z.proj,h.complexStructure z.proj z.snd⟩

theorem smooth_J :
    letI := h.charted
    letI := h.real ∞
    ContMDiff ((𝓘(ℝ,H n)).prod 𝓘(ℝ,H n)) ((𝓘(ℝ,H n)).prod 𝓘(ℝ,H n)) ∞ h.Jmap := by
  let := h.charted
  let := h.real ∞
  intro z
  let M := (𝓘(ℝ,H n)).prod 𝓘(ℝ,H n)
  have hid : ContMDiffAt M M ∞ (id : TangentBundle 𝓘(ℝ,H n) X → _) z := contMDiffAt_id
  obtain ⟨hp,ht⟩ := contMDiffAt_totalSpace_iff.mp hid
  refine contMDiffAt_totalSpace_iff.mpr ⟨hp,?_⟩
  let L : H n →L[ℝ] H n := I • ContinuousLinearMap.id ℝ (H n)
  have hl : ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,H n) ∞ L
      ((trivializationAt (H n) (TangentSpace 𝓘(ℝ,H n)) z.proj z).2) :=
    contMDiffAt_iff_contDiffAt.mpr L.contDiff.contDiffAt
  apply (hl.comp z ht).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.preimage_mem_nhds
    ((h.coord z.proj).open_source.mem_nhds (h.mem z.proj))] with v hv
  exact h.J_coordinates z.proj v.proj hv v.snd

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
