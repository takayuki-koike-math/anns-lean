module

public import ANNS.ChapterIII.AdjunctionPrime

/-! # ANNS III.2.145 and Exercise III.3(i). Self-intersection, degree of the normal line, and adjunction in degrees -/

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

theorem normal_degree :
    (branch a r P hp).degree (lineOf A.manifold (single P)) =
      algebraicDegree (branch a r P hp).pure (Line.cl (normalLine a r P hp hr)) := by
  rw [normal_restriction,Branch.degree_eq]

theorem example_2_145 :
    pair A.manifold (A.pure_iff.mpr a) r (unitCycle P hp) (single P) =
      algebraicDegree (branch a r P hp).pure (Line.cl (normalLine a r P hp hr)) :=
  (pair_prime _ _ _ _ _ _).trans (normal_degree a r P hp hr)

include hr in
theorem genus_formula :
    2 * (genus (branch a r P hp).atlas : ℤ) - 2 =
      (branch a r P hp).degree (Line.cl (Tangent.canonical a)) +
        pair A.manifold (A.pure_iff.mpr a) r (unitCycle P hp) (single P) := by
  rw [← canonical_degree (branch a r P hp).pure,canonicalClass,
    adjunction_pic (branch a r P hp).pure (param_section a r P hp hr),
    param_morphism a r P hp hr,pair_prime,lineOf_bundle,map_add,map_add]
  rfl

include hr in
theorem exercise_3_i_prime :
    HolBundle.Isomorphic (Tangent.canonical (branch a r P hp).pure)
      (Line.tensor (backLine (param_section a r P hp hr) (Tangent.canonical a))
        (normalLine a r P hp hr)) :=
  exercise_3_i _ _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction