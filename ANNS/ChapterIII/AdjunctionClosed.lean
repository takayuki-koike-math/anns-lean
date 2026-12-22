module

public import ANNS.ChapterIII.AdjunctionHypersurface
public import ANNS.ChapterIII.ProperInclusion
public import ANNS.ChapterIII.VanishingSubspace

/-! # ANNS III.2.145 and Exercise III.3(i). Adjunction for arbitrary closed smooth curves, including noncompact and disconnected curves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas AnalyticGeometry.Codimension Dimension SmoothLocus
variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure 2) {Z : Set X} (j : IsSubmanifold A Z) (b : j.atlas.Pure 1)

omit [T2Space X] [SecondCountableTopology X] in
include b in
theorem curve_at {x : X} (hx : x ∈ Z) : SmoothLocus.At A.object Z x 1 := by
  unfold SmoothLocus.At
  rw [atlas_vanishing]
  let z : Z := ⟨x,hx⟩
  have hm : ModeledAt j.atlas.object z 1 := j.atlas.pure_iff.mpr b z
  exact ⟨⟨x,(Atlas.vanishing_support j.analytic).ge hx⟩,rfl,
    hm.ofIsoAt j.closedIso (Subtype.ext (j.closedIso_base z))⟩

include a b in
theorem curve_hypersurface : Hypersurface A.object Z := by
  refine ⟨A.manifold,(AnalyticGeometry.atlas_iff A).mpr j.analytic,fun x hx => ?_⟩
  exact atPoint_eq (smooth (A.pure_iff.mpr a x)) (curve_at j b hx).dimension

abbrev curveDivisor := reducedDivisor (curve_hypersurface a j b)

theorem curve_regular :
    RegularZero (Y:=TopCat.of Z) (B:=j.atlas) a (Subtype.val : Z → X) (divisorLine (curveDivisor a j b))
      (defining (reduced (curve_hypersurface a j b))) := by
  apply regular_divisor (Y:=TopCat.of Z) a _ j.immersion
  intro y
  rw [curveDivisor,support_eq]
  exact regularPart_iff.mpr ⟨1,curve_at j b y.property⟩

abbrev normalBundle := normal (Y:=TopCat.of Z) b (curve_regular a j b)

theorem exercise_3_i_closed :
    HolBundle.Isomorphic (Tangent.canonical b)
      (Line.tensor (backLine (curve_regular a j b) (Tangent.canonical a))
        (normalBundle a j b)) :=
  exercise_3_i (Y:=TopCat.of Z) b (curve_regular a j b)

theorem normalBundle_class :
    Line.cl (normalBundle a j b) =
      Intersection.restrictLine (morphism j.inclusion)
        (CurveIndex.lineOf A.manifold (curveDivisor a j b)) := by
  rw [CurveIndex.lineOf_bundle]
  exact normal_class (Y:=TopCat.of Z) b (curve_regular a j b)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction