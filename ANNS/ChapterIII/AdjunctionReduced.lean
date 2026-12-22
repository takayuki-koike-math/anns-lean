module

public import ANNS.ChapterIII.AdjunctionLifts
public import ANNS.ChapterIII.KodairaOpenSections

/-! # ANNS III.2.145 and Exercise III.3(i). The canonical section of a reduced divisor has a simple zero at every smooth point -/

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

open Atlas IsLocalRing KodairaEmbedding
open QuotientCoherence (germAt)
open DefiningIdeal AnalyticGeometry.Codimension SmoothLocus Dimension
open Cartier Cartier.Twist Intersection
variable [T2Space X] [SecondCountableTopology X]
    {x : X} {D : Weil.Divisor A.object}
open scoped ENat

abbrev divisorLine (D : Weil.Divisor A.object) :=
  Cartier.Twist.bundle A (ofWeil A.manifold D)

def defining (hd : Intersection.Reduced D) (x : X) : (divisorLine (A:=A) D).V x :=
  ev _ x (DivisorMetric.sectionD _ (Intersection.effective A.manifold hd.effective))

theorem defining_good (hd : Intersection.Reduced D) (x : X) :
    (divisorLine (A:=A) D).data.Good (defining hd) x :=
  good_sectionAt _ (bundleSection _ (Intersection.effective A.manifold hd.effective)) x

theorem defining_zero (hd : Intersection.Reduced D) (x : X) :
    defining hd x = 0 ↔ x ∈ Weil.support D := by
  unfold defining
  rw [DivisorMetric.support,toWeil_ofWeil]

theorem defining_simple (a : A.Pure 2) (hd : Intersection.Reduced D)
    (hr : x ∈ Reduction.regularPart A.object (Weil.support D))
    (e : Equation (ofWeil A.manifold D)) (hx : x ∈ e.domain) :
    normalForm (divisorLine D) a (defining hd) x e x ≠ 0 := by
  let h := Intersection.effective A.manifold hd.effective
  let r : A.Ring e.domain := Cartier.Twist.coefficient h e.defines
  have hu : ∀ y : e.domain, r.val y = component (divisorLine D) (defining hd) e y.val :=
    fun y => (Atlas.value r y).symm.trans (DivisorMetric.section_value _ h e y).symm
  obtain ⟨t,ht⟩ := curve_equation a hd hr e hx
  apply regular_grad a
  exact regular_parameter a hx r (component_good _ _ (defining_good hd x) hx) hu t ht

theorem regular_divisor (a : A.Pure 2) (hd : Intersection.Reduced D)
    (hi : B.Immersion A F) (hr : ∀ y,F y ∈ Reduction.regularPart A.object (Weil.support D)) :
    RegularZero (B:=B) a F (divisorLine D) (defining hd) where
  immersion := hi
  good := defining_good hd
  zero y := (defining_zero hd _).mpr
    (regularPart_sub (Crossings.support_hypersurface A.manifold hd.effective).2.1 (hr y))
  simple y := defining_simple a hd (hr y) _ ((divisorLine D).data.cover (F y)).choose_spec

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction