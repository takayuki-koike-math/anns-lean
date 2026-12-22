module

public import ANNS.ChapterIII.PlaneCurveDegree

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
open MeasureTheory

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] [ConnectedSpace Y] {B : Atlas Y}

theorem algebraic_real_zero (b : B.Pure 1) (L : Picard.Classes B.object)
    (hz : Sheaf.H.map (integersReal (TopCat.of Y)) 2 (Picard.c1 (example_2_31_i B.manifold) L) = 0) : algebraicDegree b L = 0 := by
  let _ : MeasurableSpace Y := borel _
  let _ : BorelSpace Y := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  obtain ⟨D,rfl⟩ := onto_divisors b L
  let v := CurveMass.divisorFactor b D
  have e : Line.cl v.obj = lineOf B.manifold D := CurveMass.line_divisor (A:=B) D b
  have he : ChernProduct.cl v = 0 := by
    apply (deRhamTwo (X:=TopCat.of Y) (Dolbeault.ScalarForms.line B)).injective
    rw [ChernProduct.cl_picard (example_2_31_i B.manifold),e,hz,map_zero,map_zero]
  let t := ChernProduct.Trace.manifold g
  have hs : t.number [v] = t.number [v] + t.number [v] :=
    t.head_add [] (u:=v) (w:=v) (v:=v) (by rw [he,zero_add])
  have ht : t.number [v] = 0 := add_left_cancel ((add_zero _).trans hs).symm
  apply (Int.cast_injective (α:=ℂ))
  rw [← e,← CurveMass.trace_degree g v,Int.cast_zero]
  exact ht


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
