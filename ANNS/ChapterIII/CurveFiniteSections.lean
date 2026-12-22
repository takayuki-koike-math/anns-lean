module

public import ANNS.ChapterIII.LineEulerCharacteristic
public import ANNS.ChapterIII.SerreSheafCoefficients
public import ANNS.ChapterIII.BundleRecovery

/-! # ANNS III.2, (197). Finiteness for every Picard class via Dolbeault comparison -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

variable {X : Type} [TopologicalSpace X] [T2Space X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

variable [CompactSpace X] {M : Mod A.object} (m : Modules.Invertible M)

include b m in
theorem finite_pair : FinitePair A.object M := by
  let e := HolBundle.Gluing.sectionIso (A:=A) m
  exact finite_of_both A.object (Serre.finite_pair b e 0 0).1 (Serre.finite_pair b e 1 0).1

theorem section_of_index (h : 0 < index A.object (lineClass M m)) (b : A.Pure 1) :
    ∃ s : (sections A.object).obj M, s ≠ 0 :=
  nonzero_of_pos A.object (finite_pair b m) h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex