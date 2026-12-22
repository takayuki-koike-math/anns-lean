module

public import ANNS.ChapterIII.PlaneCurveCoefficients

/-! # ANNS Exercise III.3. The restriction of degree-two complex cohomology is injective if it is nonzero -/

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

theorem kernel_test {Y : TopCat.{0}} (g : Y ⟶ ambient)
    {a b : Coeff ambient} (ha : pullCoeff g a ≠ 0) (hb : pullCoeff g b = 0) :
    b = 0 := by
  obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one coeff_dimension
    (show a ≠ 0 from fun h => ha (h ▸ map_zero _)) b
  rw [map_smul,smul_eq_zero] at hb
  rw [hb.resolve_right ha,zero_smul]


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
