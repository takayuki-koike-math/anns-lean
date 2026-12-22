module

public import ANNS.ChapterIII.CurveEllipticSections
public import ANNS.ChapterIII.CurveCanonicalTypes

/-! # ANNS v1.2 p.517, III.2.178. A nowhere-vanishing differential without computing the canonical degree -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open Descent CurveIndex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} (b : A.Pure 1)
attribute [local instance] CurveIndex.carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]


open HolBundle HolBundle.Presentation Principal

theorem class_zero (hg : genus A = 1) : canonicalClass b = 0 := by
  have hn : hZero A.object (canonicalClass b) ≠ 0 := by rw [hZero_canonical,hg]; decide
  obtain ⟨D,hd,hc⟩ := effective_class b hn
  by_cases h : D = 0
  · rw [← hc,h,map_zero]
  obtain ⟨P,hP⟩ := remove_one D hd h
  exfalso
  apply no_canonical_split b hg P _ hP
  rw [← map_add,add_comm,sub_add_cancel,hc]

theorem frame_of_genus_one (hg : genus A = 1) :
    Nonempty ((Tangent.canonical b).data.Frame ⊤) := by
  rw [← Presentation.trivial_iff_frame,Line.trivial_iff]
  exact class_zero b hg

theorem frame_criterion :
    genus A = 1 ↔ Nonempty ((Tangent.canonical b).data.Frame ⊤) := by
  refine ⟨frame_of_genus_one b,fun h ↦ ?_⟩
  rw [← Presentation.trivial_iff_frame,Line.trivial_iff] at h
  change canonicalClass b = 0 at h
  rw [← hZero_canonical b,h,hZero_trivial b]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
