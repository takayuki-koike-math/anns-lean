module

public import ANNS.ChapterIII.CurveChangeDegree
public import ANNS.ChapterIII.AdjunctionPull
public import ANNS.ChapterIII.HolomorphicImmersion

/-! # ANNS v1.2 p.516. Transport of degrees along an atlas isomorphism -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveReference

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open HolBundle
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}


open Intersection Cartier.Puncture

theorem immersion (e : A.Biholo B) : A.Immersion B e.e := by
  intro x
  apply (Atlas.left_inverse_iff (e.hol x)).mpr
  exact ⟨e.e.symm,e.inv _,Eventually.of_forall e.e.symm_apply_apply⟩

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y] [ConnectedSpace Y]
    (a : A.Pure 1) (b : B.Pure 1) (e : A.Biholo B)

def branch : Branch B.object where
  Y := TopCat.of X
  hausdorff := inferInstanceAs (T2Space X)
  compact := inferInstanceAs (CompactSpace X)
  countable := inferInstanceAs (SecondCountableTopology X)
  connected := inferInstanceAs (ConnectedSpace X)
  atlas := A
  pure := a
  map := e.toIso.hom

theorem degree_restrict (D : Picard.Classes B.object) :
    algebraicDegree a (restrictLine e.toIso.hom D) = algebraicDegree b D :=
  Branch.bijective_degree (X:=TopCat.of Y) (A:=B) b (branch a e) e.e.bijective
    (section_surj e.toIso.hom_inv_id) D

theorem degree_pull (M : HolBundle.Object B 1) :
    algebraicDegree a (Line.cl (M.data.pullObject e.hol)) = algebraicDegree b (Line.cl M) := by
  refine Eq.trans ?_ (degree_restrict a b e (Line.cl M))
  exact congrArg (algebraicDegree a)
    (Adjunction.pull_class (X:=TopCat.of Y) (Y:=TopCat.of X) (A:=B) (B:=A) M e.hol).symm

end ANNS.ChapterIII.ComplexGeometry.CurveReference
