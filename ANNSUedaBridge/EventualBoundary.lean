module

public import ANNSUedaBridge.SteinRestriction

/-! # ANNS IV.1.41. Exactness of the cocycle presentation at the level of germs. -/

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

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions Panels
open scoped Panels Functions
namespace Shrinking.SteinSequence
variable (S : SteinSequence C)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

/-- A class dies as a germ precisely when the cocycle becomes a
boundary at some finite stage, on all the indicated intersections. -/
theorem zero_iff_boundary (v : (S.panels n).cycles) :
    (S.panels n).toGerm v = 0 ↔
      ∃ m,∃ h : n ≤ m, ∃ b,(S.panels m).boundary b = S.res h v := by
  constructor
  · let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
    intro hz
    obtain ⟨t,ht⟩ := ((S.panels n).exact_iff A hc v).mp hz
    have h : C ⊆ (iSup t.window : Opens X) := fun x hx => Opens.mem_iSup.mpr (t.property.2 x hx)
    obtain ⟨m,hm,hw⟩ := ((eventually_ge_atTop n).and (S.cofinal_union h)).exists
    exact ⟨m,hm,t.zero_refinement ht (S.refines hm) hw⟩
  rintro ⟨m,h,b,he⟩
  rw [← S.res_class h v,← he]
  exact (S.panels m).boundary_zero b

theorem eventual_boundary (v : (S.panels n).cycles) :
    (S.panels n).toGerm v = 0 ↔
      ∀ᶠ m in atTop, ∃ h : n ≤ m, ∃ b,(S.panels m).boundary b = S.res h v := by
  rw [S.zero_iff_boundary hr hc]
  refine ⟨?_,fun h => h.exists⟩
  rintro ⟨k,h,b,he⟩
  filter_upwards [eventually_ge_atTop k] with m hm
  exact ⟨h.trans hm,S.resZero hm b,by rw [← S.res_commutes,he,S.res_trans]⟩

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
