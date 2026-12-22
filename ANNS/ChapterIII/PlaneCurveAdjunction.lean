module

public import ANNS.ChapterIII.PlaneCurveUnique

/-! # ANNS Exercise III.3. Adjunction gives the restriction of O(d−3) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

abbrev twistClass (n : ℤ) := Line.cl (Tautological.twist (basis 2) n)

theorem twist_class (n : ℤ) : twistClass n = n • hpClass := by
  rw [twistClass,Tautological.twist_class,hpClass,hyperplane,Line.dual_class,smul_neg,neg_smul]

abbrev canon : Picard.Classes R := Line.cl canonical

theorem canonical_twist : canon = twistClass (-3) := by
  rw [canon,canonical_class,twistClass,Tautological.twist_class,neg_neg]
  exact (natCast_zsmul (Line.cl taut) 3).symm

theorem canonical_restriction (P : Component R) (hp : Smooth P) :
    Line.cl (Tangent.canonical (branch P).pure) =
      restrictLine (branch P).map (canon + lineOf manifold (single P)) := by
  let a := pureStd 2
  let c := Adjunction.param_section (X:=ambient) (A:=standard 2) a res P (compactPrime P) hp
  refine (Adjunction.adjunction_pic (branch P).pure c).trans ?_
  rw [Adjunction.param_morphism (X:=ambient) (A:=standard 2) a res P (compactPrime P) hp]
  exact congrArg (fun L => restrictLine (branch P).map (canon + L))
    (lineOf_bundle (standard 2) (single P)).symm

namespace Equation
variable (f : Equation d)

theorem adjunction_class :
    canon + lineOf manifold f.weil = twistClass ((d : ℤ) - 3) := by
  rw [canonical_twist,f.line_class,twist_class,twist_class,sub_eq_add_neg,add_smul,natCast_zsmul,add_comm]

theorem canonical_prime {P : Component R} (hp : Smooth P) (he : f.weil = single P) :
    Line.cl (Tangent.canonical (branch P).pure) =
      restrictLine (branch P).map (twistClass ((d : ℤ) - 3)) := by
  rw [canonical_restriction P hp,← he,f.adjunction_class]

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
