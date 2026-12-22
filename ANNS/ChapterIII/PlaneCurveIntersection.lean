module

public import ANNS.ChapterIII.PlaneCurveDetection
public import ANNS.ChapterIII.PlaneCurveRank
public import ANNS.ChapterIII.PlaneCurveAway

/-! # ANNS Exercise III.3. Any two nonsingular plane primes meet -/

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

open OrderedCech.TopologicalComparison Comparison.BaseMap
open HolBundle.Presentation HolBundle.Presentation.Hodge
open LocalDeRham (constantCohomology constantIso scalars)
open Oka.Grauert.Serre (mult)

theorem test_nonzero (Q : Component R) (hs : Smooth Q) :
    c1C manifold (lineOf manifold (single Q)) ≠ 0 := by
  intro e
  have hn := restriction_zero (linePrime 0 0) _ e
  rw [degree_symm,prime_class] at hn
  exact (positive Q hs).ne' hn

theorem class_on (P : Component R) (hp : Smooth P) :
    pullCoeff (branch P).map.val.base (c1C manifold hpClass) ≠ 0 := by
  intro h
  apply (positive P hp).ne'
  apply algebraic_zero (branch P).pure
  exact (pull_c1C manifold (branch P).atlas.manifold _ _).symm.trans h

theorem meet_primes (P Q : Component R) (hp : Smooth P) (hq : Smooth Q) :
    ¬ Disjoint P.val Q.val := by
  intro h
  apply test_nonzero Q hq
  apply kernel_test _ (class_on P hp)
  exact (pull_c1C manifold (branch P).atlas.manifold (branch P).map _).trans
    ((congrArg (c1C (branch P).atlas.manifold) (restrict_disjoint P Q h)).trans (map_zero _))


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
