module

public import ANNS.ChapterIII.AdjunctionReduced
public import ANNS.ChapterIII.AdjunctionImmersion
public import ANNS.ChapterIII.IntersectionPrime
public import ANNS.ChapterIII.CurveRiemannRochFormula

/-! # ANNS III.2.145 and Exercise III.3(i). The branch used in self-intersection is immersed everywhere on a smooth curve -/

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

open Atlas Integration CurveIndex Intersection Principal Modification
variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure 2) (r : Resolver A.object) (P : Weil.Component A.object)
    (hp : IsCompact P.val) (hr : P.val ⊆ Reduction.regularPart A.object P.val)

abbrev branch := primeBranch A.manifold (A.pure_iff.mpr a) r P hp

def param : (branch a r P hp).Y → X := (branch a r P hp).toFun

theorem param_mem (y : (branch a r P hp).Y) : param a r P hp y ∈ P.val :=
  ((r P hp).image P.property.1).le (mem_range_self y)

include hr in
theorem param_immersion :
    (branch a r P hp).atlas.Immersion A (param a r P hp) := by
  apply immersion_of_stalks (A:=A) (B:=(branch a r P hp).atlas) (branch a r P hp).map
  exact fun y => surj_source (r P hp) y (hr (param_mem a r P hp y))

include hr in
theorem param_section :
    RegularZero (B:=(branch a r P hp).atlas) a (param a r P hp)
      (divisorLine (single P)) (defining (single_reduced P)) := by
  apply regular_divisor a _ (param_immersion a r P hp hr)
  intro y
  rw [single_support]
  exact hr (param_mem a r P hp y)

abbrev normalLine := normal (branch a r P hp).pure (param_section a r P hp hr)

include hr in
theorem param_morphism :
    morphism (param_section a r P hp hr).immersion.regular = (branch a r P hp).map :=
  (Atlas.unique _ (fun _ => rfl)).symm

theorem normal_restriction :
    Line.cl (normalLine a r P hp hr) =
      restrictLine (branch a r P hp).map (lineOf A.manifold (single P)) := by
  rw [normalLine,normal_class,param_morphism a r P hp hr,lineOf_bundle]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction