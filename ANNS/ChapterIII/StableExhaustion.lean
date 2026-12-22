module

public import ANNS.ChapterIII.StableEvents

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Schedule

theorem Expand.stages (h : Expand R W) (hc : IsComplexSpace R) (hr : Reduced R)
    (s : SmoothOff R W) (hw : AnalyticSubset R W) (d : Dense Wᶜ) :
    ∃ b : Stages R W, b.Escapes ∧ b.Finishes := by
  let := hc.hausdorff
  let := hc.countable
  let := remark_2_30 hc
  let D := CompactExhaustion.choice R.space
  obtain ⟨p,l,a,t,e,v⟩ := h.sequence D hc hr
  exact ⟨sequenceStages D hw d a e,sequence_escapes D hw d a e t v,
    sequence_finishes D hw d a e v s⟩

end Schedule

/-- A relative finite extension property gives the full noncompact
conclusion, including the locally finite tower in III.2.72. -/
theorem resolved_of_finite_extensions (h : IsComplexSpace R) (hr : Reduced R)
    (a : Schedule.Expand R (singular R)) : Parallel.Resolved R :=
  resolved_iff_escape.mpr (a.stages h hr (singular_smooth_off R)
    (SingularLocus.analytic h) (dense_outside h hr))


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
