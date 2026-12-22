module

public import ANNS.ChapterIII.TraceComparison
public import ANNS.ChapterIII.PureByBranches
public import ANNS.ChapterIII.IrreducibleClosedSpace
public import ANNS.ChapterIII.NonreducedSingular
public import ANNS.ChapterIII.CurveOrders

/-! # ANNS III.2.142. Compactness and connectedness upstairs on a resolution of an irreducible compact curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

variable (s : Source R Z)
open Reduction
theorem compact_up (ha : AnalyticSubset R Z) (hc : IsCompact Z) :
    CompactSpace s.domain.space := by
  have h := s.proper.isCompact_preimage hc
  rw [show s.project ⁻¹' Z = univ from eq_univ_of_forall (fun x =>
    (s.image ha).le (mem_range_self x))] at h
  exact ⟨h⟩

theorem regular_connected (h : IsComplexSpace R) (ha : AnalyticSubset R Z)
    (hi : Components.Irreducible R Z) : IsConnected (regularPart R Z) := by
  obtain ⟨hs,hr,_⟩ := (canonical h ha).2
  have h₁ := (Dimension.irreducible_iff_connected hs).mp ((Components.canonical_iff h ha).mpr hi)
  rw [← SingularLocus.regular_eq hs hr] at h₁
  exact h₁.image _ (vanishing R Z).inclusion_closed.continuous.continuousOn

theorem connected_up (h : IsComplexSpace R) (ha : AnalyticSubset R Z)
    (hi : Components.Irreducible R Z) : ConnectedSpace s.domain.space := by
  let _ := isConnected_iff_connectedSpace.mp (regular_connected h ha hi)
  have hu : IsConnected (s.good : Set s.domain.space) := isConnected_iff_connectedSpace.mpr
    (s.regularHomeo.symm.surjective.connectedSpace s.regularHomeo.symm.continuous)
  have hd : Dense (s.good : Set s.domain.space) := s.modification.dense
  have hc := hu.closure
  rw [hd.closure_eq] at hc
  exact connectedSpace_iff_univ.mpr hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection