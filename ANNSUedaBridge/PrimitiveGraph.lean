module

public import ANNSUedaBridge.SteinUniform

/-! # ANNS IV.1.43. The graph and projection for primitive control in IV.1.35. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

namespace Lifting
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G]
    (V : Submodule ℂ E) (r : E →L[ℂ] F) (d : G →L[ℂ] F)

def defect : (V × G) →L[ℂ] F :=
  (r.comp V.subtypeL).comp (ContinuousLinearMap.fst ℂ V G) -
    d.comp (ContinuousLinearMap.snd ℂ V G)

/-- The space of pairs (z,c) satisfying r z = d c in (274). -/
abbrev graph := (defect V r d).ker

theorem mem_graph {p : V × G} : p ∈ graph V r d ↔ r p.1.val = d p.2 := sub_eq_zero

def proj : graph V r d →L[ℂ] V :=
  (ContinuousLinearMap.fst ℂ V G).comp (graph V r d).subtypeL

theorem onto (h : ∀ x ∈ V,∃ y,d y = r x) : Surjective (proj V r d) := by
  intro x
  obtain ⟨y,hy⟩ := h x x.property
  exact ⟨⟨(x,y),(mem_graph V r d).mpr hy.symm⟩,rfl⟩

theorem control (h : IsOpenMap (proj V r d)) {W : Set G} (hw : W ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : V),∀ x ∈ U,∃ y ∈ W,d y = r x.val := by
  let f : graph V r d → G := Prod.snd ∘ Subtype.val
  have hf : Continuous f := continuous_snd.comp continuous_subtypeVal
  have he : f ⁻¹' W ∈ 𝓝 0 := hf.continuousAt.preimage_mem_nhds hw
  refine ⟨proj V r d '' (f ⁻¹' W),?_,?_⟩
  · exact (map_zero (proj V r d)) ▸ h.image_mem_nhds he
  rintro x ⟨p,hp,rfl⟩
  exact ⟨f p,hp,((mem_graph V r d).mp p.property).symm⟩

end Lifting

end
end ANNS.ChapterIV.JetTopology
