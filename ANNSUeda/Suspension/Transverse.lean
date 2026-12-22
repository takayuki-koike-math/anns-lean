module

public import ANNS.ChapterIII.EllipticVariationChart

/-! # ANNS IV.7. Representing an invertible transverse germ on two open sets. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


/-- A holomorphic transverse germ with an invertible first derivative.
The source and target need not coincide. -/
structure Germ where
  e : OpenPartialHomeomorph ℂ ℂ
  zero : (0:ℂ) ∈ e.source
  fixed : e 0 = 0
  regular : AnalyticOnNhd ℂ e e.source
  inverse : AnalyticOnNhd ℂ e.symm e.target
  nonzero : deriv e 0 ≠ 0

namespace Germ

theorem represents {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (hn : deriv f 0 ≠ 0) : ∃ h : Germ,(h.e : ℂ → ℂ) = f := by
  have hf := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hn
  let e := hf.toOpenPartialHomeomorph f
  have he : (0:ℂ) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have hi : AnalyticAt ℂ e.symm (f 0) := e.analyticAt_symm' he ha hf.hasFDerivAt.fderiv
  obtain ⟨U,hs,ho,hz'⟩ := mem_nhds_iff.mp (ha.eventually_analyticAt.and
    (ha.continuousAt.eventually hi.eventually_analyticAt))
  refine ⟨⟨e.restrOpen U ho,⟨he,hz'⟩,hz,fun _ hx => (hs hx.2).1,?_,hn⟩,rfl⟩
  intro y hy
  have hh : AnalyticAt ℂ e.symm (e (e.symm y)) := (hs hy.2).2
  rwa [e.right_inv hy.1] at hh

variable (h : Germ)

theorem target : (0:ℂ) ∈ h.e.target := h.fixed ▸ h.e.map_source h.zero

theorem symm_zero : h.e.symm 0 = 0 := by
  simpa only [h.fixed] using h.e.left_inv h.zero

theorem zero_iff {z : ℂ} (hz : z ∈ h.e.source) : h.e z = 0 ↔ z = 0 :=
  ⟨fun e => h.e.injOn hz h.zero (e.trans h.fixed.symm),fun e => e.symm ▸ h.fixed⟩

abbrev multiplier := deriv h.e 0

end Germ

end
end ANNS.ChapterIV.Suspension
