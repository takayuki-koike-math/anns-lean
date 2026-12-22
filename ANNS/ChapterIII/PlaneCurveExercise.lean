module

public import ANNS.ChapterIII.PlaneCurveComparison

/-! # ANNS Exercise III.3. Adjunction, degree, connectedness, genus and the first three values -/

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

open Atlas
namespace Equation
variable (f : Equation d) (hd : 1 ≤ d) (hr : Intersection.Reduced f.weil)
    (hs : f.Nonsingular)

theorem exercise_3_ii :
    HolBundle.Isomorphic canonical (Line.power taut 3) ∧
    HolBundle.Isomorphic (Cartier.Twist.bundle (standard 2) f.divisor)
      (Tautological.twist (basis 2) d) ∧
    degree (cycle f.weil) hpClass = (d:ℤ) :=
  ⟨canonical_iso,f.divisor_iso,f.degree_eq⟩

include hd in
theorem genus_locus : genus (f.riemann hr hs) = (d-1)*(d-2)/2 := by
  let _ := isCompact_iff_compactSpace.mp f.compact
  exact (f.genus_independent hd hs (f.dim hr hs) (Homeomorph.refl _)).trans
    (f.genus_curve hd hr hs)

include hd in
theorem degree_locus :
    let _ := isCompact_iff_compactSpace.mp f.compact
    let _ := isConnected_iff_connectedSpace.mp (f.connected hd hs)
    algebraicDegree (f.dim hr hs) (restrictLine (f.incl hr hs) hpClass) = (d : ℤ) := by
  dsimp only
  let _ := isCompact_iff_compactSpace.mp f.compact
  let _ := isConnected_iff_connectedSpace.mp (f.connected hd hs)
  exact (f.branch_degree hd hr hs hpClass).symm.trans (f.degree_curve hd hr hs)

include hd in
theorem exercise_3_iii :
    IsConnected f.locus ∧
    HolBundle.Isomorphic (Tangent.canonical (f.dim hr hs)) (f.onZ hr hs ((d:ℤ)-3)) ∧
    genus (f.riemann hr hs) = (d-1)*(d-2)/2 :=
  ⟨f.connected hd hs,f.canonical_iso_locus hr hs,f.genus_locus hd hr hs⟩

theorem genus_1 (f : Equation 1) (hr : Intersection.Reduced f.weil) (hs : f.Nonsingular) :
    genus (f.riemann hr hs) = 0 := f.genus_locus (by decide) hr hs

theorem genus_2 (f : Equation 2) (hr : Intersection.Reduced f.weil) (hs : f.Nonsingular) :
    genus (f.riemann hr hs) = 0 := f.genus_locus (by decide) hr hs

theorem genus_3 (f : Equation 3) (hr : Intersection.Reduced f.weil) (hs : f.Nonsingular) :
    genus (f.riemann hr hs) = 1 := f.genus_locus (by decide) hr hs


end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
