module

public import ANNS.ChapterIII.SimpleWindowRestriction

/-! # ANNS III.2.72. Simple normal crossings from compact windows -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000
set_option maxRecDepth 6500

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary

open CategoryTheory TopologicalSpace AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Components IdentityGluing Crossings
attribute [local instance] OpenLift.incl_open
variable {R T S : LocRingSpC}

/-- Simple normal crossings can be checked on opens containing arbitrary
compact subsets. A single small chart at a point need not detect a component
that returns to that point along several branches. -/
theorem simple_of_compact_windows {T : LocRingSpC} {D : Set T.space}
    (h : IsComplexManifold T)
    (hw : ∀ K : Set T.space, IsCompact K → ∃ U : Opens T.space,
      K ⊆ (U : Set T.space) ∧ Simple (T.restrict U) ((T.inclusion U).val.base ⁻¹' D)) :
    Simple T D := by
  have small (x : T.space) : ∃ U : Opens T.space, x ∈ U ∧
      Simple (T.restrict U) ((inclusion T U).val.base ⁻¹' D) := by
    obtain ⟨U,hu,hs⟩ := hw {x} isCompact_singleton
    exact ⟨U,hu rfl,hs⟩
  have hd : AnalyticSubset T D := by
    apply Branches.analytic_all.mpr
    intro x
    obtain ⟨U,hu,hs⟩ := small x
    let y : (T.restrict U).space := ⟨x,hu⟩
    exact SingularLocus.open_test (inclusion T U) (Branches.analytic_all.mp hs.1.1.2.1 y)
  refine ⟨⟨⟨h,hd,?_⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨U,hu,hs⟩ := small x
    let y : (T.restrict U).space := ⟨x,hu⟩
    exact (codim_open (inclusion T U) D y).trans (hs.1.1.2.2 y hx)
  · intro x hx
    obtain ⟨U,hu,hs⟩ := small x
    let y : (T.restrict U).space := ⟨x,hu⟩
    exact NormalAt.open_image (inclusion T U) (hs.1.2 y hx)
  intro B hb x hx
  obtain ⟨K,hk,hxk,w⟩ := component_germ_window (example_2_31_i h) hd hb hx
  obtain ⟨U,hu,hs⟩ := hw K hk
  let i := inclusion T U
  let y : (T.restrict U).space := ⟨x,hu hxk⟩
  obtain ⟨Z,hZ,he⟩ := w U hu y rfl
  obtain ⟨n,hn⟩ := hs.2 Z hZ y (he.self_of_nhds.mp hx)
  have eq : ∀ᶠ z in 𝓝 y, z ∈ i.val.base ⁻¹' B ↔ z ∈ Z := he
  exact ⟨n,(SmoothLocus.open_iff i B).mpr ((SmoothLocus.congr eq).mpr hn)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
