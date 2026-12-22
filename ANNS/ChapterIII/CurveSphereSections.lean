module

public import ANNS.ChapterIII.CurveEllipticFrame
public import ANNS.ChapterIII.CurveProjectiveEmbedding

/-! # ANNS v1.2 p.517, III.2.178. The degree-one complete system on a curve of genus zero -/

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

open Principal HolBundle HolBundle.Presentation KodairaEmbedding
open ANNS.Projective
open scoped LinearAlgebra.Projectivization


include b in
theorem degree_one_sections (hg : genus A = 0) (P : Weil.Component A.object) :
    hZero A.object (lineOf A.manifold (single P)) = 2 := by
  have hk := add_point b (canonicalClass b - lineOf A.manifold (single P)) P
  rw [sub_add_cancel,hZero_canonical] at hk
  have hi := increments b 0 P
  rw [zero_add,index_trivial b,index_rr b] at hi
  omega

theorem vanish_negative_one {M : Mod A.object} (m : Modules.Invertible M)
    (hg : genus A = 0) (he : algebraicDegree b (lineClass M m) = -1) :
    IsZero ((first A.object).obj M) := by
  have hz := negative b (lineClass M m) (by omega)
  rw [hZero_line] at hz
  have hi : index A.object (lineClass M m) = 0 := by
    rw [degree_eq,index_trivial b] at he
    omega
  rw [index_line,chi,hz] at hi
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (Scalar.zero_iff _ _ (finite_pair b m).2).mp
  omega

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
