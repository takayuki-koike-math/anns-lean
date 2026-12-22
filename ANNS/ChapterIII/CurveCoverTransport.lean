module

public import ANNS.ChapterIII.CurveCoverComparison

/-! # ANNS III.2.178. Holomorphicity of a covering after identifying the total space -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

variable {q : Y → X} (hq : IsCoveringMap q)
    {C : Atlas Z} (e : C.Biholo (Atlas.Lift.atlas A hq.isLocalHomeomorph))

theorem change_source :
    Atlas.Lift.LocalBiholo A (hq.comp_homeomorph e.toHomeomorph).isLocalHomeomorph C := by
  let r := q ∘ e.toHomeomorph
  let h : IsLocalHomeomorph r := (hq.comp_homeomorph e.toHomeomorph).isLocalHomeomorph
  refine ⟨(Atlas.Lift.projection A hq.isLocalHomeomorph).comp e.hol,?_⟩
  intro z
  let f := h.localInverseAt z
  have hf : ContinuousAt f (r z) := f.continuousAt h.apply_self_mem_localInverseAt_source
  have hE : A.RegularAt (Atlas.Lift.atlas A hq.isLocalHomeomorph) (e.e ∘ f) (r z) := by
    apply Atlas.Lift.lift A hq.isLocalHomeomorph (e.hol.continuous.continuousAt.comp hf)
    apply (Atlas.identity A _).congr
    filter_upwards [f.open_source.mem_nhds h.apply_self_mem_localInverseAt_source] with y hy
    exact (h.apply_localInverseAt_of_mem hy).symm
  exact ((e.inv _).comp hE).congr (Eventually.of_forall fun y => e.e.symm_apply_apply (f y))

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
