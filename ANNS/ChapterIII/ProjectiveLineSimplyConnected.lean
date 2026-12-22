module

public import ANNS.ChapterIII.CurveGenusZero
public import ANNS.ChapterIII.TwoChartSimplyConnected
public import ANNS.ChapterIII.ProjectiveKahlerBetti

/-! # ANNS III.2.177. Projective line and the simply connected compact case -/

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

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

open ANNS.Projective
open scoped LinearAlgebra.Projectivization

open DeRham ANNS.AlgebraicTopology
open scoped ContinuousMap

open ANNS.ChapterIII.ProjectiveTopology

theorem line_simply_connected : SimplyConnectedSpace (CP 1) := by
  let _ := ProjectiveAtlas.zero_point
  let _ : SimplyConnectedSpace (puncture 1) := (retract 1).simplyConnectedSpace
  let _ : ContractibleSpace (affine 1) := (chart 1).contractibleSpace
  let _ : PathConnectedSpace (ANNS.Spheres.Round (2*0+1)) := ANNS.Spheres.unit_path _ (by omega)
  let _ := ANNS.Spheres.path_of_homotopy (overlapSphere 0)
  let _ := projective_path 1
  let _ := ANNS.Spheres.path_of_homotopy (splitHomeo 1).symm.toHomotopyEquiv
  apply (splitHomeo 1).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
  exact TwoCharts.simply_connected (open_puncture 1) (open_affine 1) (cover 1)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X] in
theorem simply_connected_of_projective_line (e : A.Biholo (ProjectiveAtlas.standard 1)) :
    SimplyConnectedSpace X := by
  let _ := line_simply_connected
  exact e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

include b in
theorem genus_zero_iff_projective_line :
    genus A = 0 ↔ Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) := by
  refine ⟨projective_line_of_genus_zero b,?_⟩
  rintro ⟨e⟩
  let _ := simply_connected_of_projective_line e
  exact genus_zero_of_simply_connected b

include b in
theorem genus_zero_iff_simply_connected :
    genus A = 0 ↔ SimplyConnectedSpace X :=
  (genus_zero_iff_projective_line b).trans
    ⟨fun ⟨e⟩ => simply_connected_of_projective_line e,fun _ => theorem_2_176_compact b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
