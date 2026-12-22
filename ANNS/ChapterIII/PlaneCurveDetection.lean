module

public import ANNS.ChapterIII.PlaneCurveChern
public import ANNS.ChapterIII.PlaneCurvePairing

/-! # ANNS Exercise III.3. A zero complex Chern class forces zero algebraic degree -/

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

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] [ConnectedSpace Y] {B : Atlas Y}

theorem algebraic_zero (b : B.Pure 1) (L : Picard.Classes B.object)
    (hz : c1C B.manifold L = 0) : algebraicDegree b L = 0 :=
  algebraic_real_zero b L (real_zero B.manifold L hz)

theorem restriction_zero (P : Component R) (L : Picard.Classes R)
    (hz : c1C manifold L = 0) : (branch P).degree L = 0 := by
  apply algebraic_zero (branch P).pure
  rw [← pull_c1C manifold,hz,map_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
