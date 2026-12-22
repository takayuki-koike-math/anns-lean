module

public import ANNS.ChapterIII.CompactCurveProjectivity
public import ANNS.ChapterIII.EqualDimensionEmbedding

/-! # ANNS III.2.177. The compact case of III.2.176, using the genus-zero linear system -/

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

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] in
theorem betti_one_vanish [SimplyConnectedSpace X] : singularBetti X 1 = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let _ : Subsingleton (SingularCohomology X ℂ 1) :=
    ⟨fun u v => (loopCharacters x).injective (by
      apply MonoidHom.ext
      intro z
      rw [Subsingleton.elim z 1,map_one,map_one])⟩
  exact Module.finrank_zero_of_subsingleton

include b in
omit [SecondCountableTopology X] [ConnectedSpace X] in
theorem genus_zero_of_simply_connected [SimplyConnectedSpace X] :
    genus A = 0 := by
  let g := Tangent.Hermitian.choose b
  have he : singularBetti X 1 = 2 * genus A := b_one g g.kahler_curve
  rw [betti_one_vanish] at he
  omega

include b in
theorem projective_line_of_genus_zero (h : genus A = 0) :
    Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) := by
  let _ := ProjectiveAtlas.standard_connected 1
  obtain ⟨F,hF⟩ := embedding_dimension b (n:=1) (by omega)
  exact ⟨hF.biholo_of_dim (fun x => (b x).trans (ProjectiveMetric.pureStd 1 (F x)).symm)⟩

include b in
omit [ConnectedSpace X] in
theorem theorem_2_176_compact [SimplyConnectedSpace X] :
    Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) :=
  projective_line_of_genus_zero b (genus_zero_of_simply_connected b)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
