module

public import ANNS.ChapterIII.SerreSchwartz

/-! # ANNS III.2.132. Passing to the quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4400
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- The neighbourhood property descends to any open linear image, even before separation. -/
theorem IsSchwartz.quotient (s : IsSchwartz E) (π : E →L[ℂ] F)
    (o : IsOpenMap π) : IsSchwartz F := by
  classical
  intro U hU
  obtain ⟨V,hV,t⟩ := s (π ⁻¹' U)
    (π.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
  refine ⟨π '' V,by simpa only [map_zero] using o.image_mem_nhds hV,fun c => ?_⟩
  obtain ⟨I,i,f,d⟩ := t c
  have sel (x : F) : ∃ a : E, x ∈ π '' V → a ∈ V ∧ π a = x := by
    by_cases hx : x ∈ π '' V
    · obtain ⟨a,ha,e⟩ := hx
      exact ⟨a,fun _ => ⟨ha,e⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose a ha using sel
  refine ⟨I,i,f ∘ a,fun x hx y hy e => ?_⟩
  have r := d _ (ha x hx).1 _ (ha y hy).1 e
  rwa [mem_preimage,map_smul,map_sub,(ha x hx).2,(ha y hy).2] at r

end ANNS.ChapterIII.SupportDuality
