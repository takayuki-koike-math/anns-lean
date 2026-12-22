module

public import ANNS.ChapterIII.PlaneCurveSlice
public import ANNS.ChapterIII.PlaneCurveGenus

/-! # ANNS Exercise III.3. The induced atlas on the actual vanishing locus -/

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

include hr hs in
theorem submanifold : IsSubmanifold (standard 2) f.locus :=
  ⟨f.compact.isClosed,fun p => ⟨1,1,slice_of_regular (X:=ambient) (A:=standard 2)
    (p:=p) (pureStd 2) hr f.support (hs p.property)⟩⟩

abbrev riemann := (f.submanifold hr hs).atlas

theorem dim : (f.riemann hr hs).Pure 1 :=
  (f.submanifold hr hs).pure_iff.mpr fun p => ⟨1,slice_of_regular
    (X:=ambient) (A:=standard 2) (p:=p) (pureStd 2) hr f.support (hs p.property)⟩

def incl := Atlas.morphism (f.submanifold hr hs).inclusion

theorem regular_zero : Adjunction.RegularZero (X:=ambient) (Y:=TopCat.of f.locus)
    (A:=standard 2) (B:=f.riemann hr hs) (pureStd 2) Subtype.val
    (Adjunction.divisorLine (X:=ambient) (A:=standard 2) f.weil)
    (Adjunction.defining (X:=ambient) (A:=standard 2) hr) := by
  apply Adjunction.regular_divisor (X:=ambient) (A:=standard 2) (Y:=TopCat.of f.locus) (pureStd 2) hr (f.submanifold hr hs).immersion
  intro y
  rw [f.support]
  exact hs y.property

theorem restricted_canonical :
    Line.cl (Tangent.canonical (f.dim hr hs)) =
      restrictLine (f.incl hr hs) (twistClass ((d:ℤ) - 3)) := by
  refine (Adjunction.adjunction_pic (Y:=TopCat.of f.locus) (f.dim hr hs) (f.regular_zero hr hs)).trans ?_
  rw [← f.adjunction_class]
  exact congrArg (fun L => restrictLine (f.incl hr hs) (canon + L))
    (lineOf_bundle (standard 2) f.weil).symm

abbrev onZ (k : ℤ) := (Tautological.twist (basis 2) k).data.pullObject
  (f.submanifold hr hs).inclusion

theorem canonical_iso_locus :
    HolBundle.Isomorphic (Tangent.canonical (f.dim hr hs)) (f.onZ hr hs ((d:ℤ)-3)) := by
  rw [← Line.eq_iff,f.restricted_canonical hr hs]
  exact Adjunction.pull_class (X:=ambient) (Y:=TopCat.of f.locus)
    (Tautological.twist (basis 2) _) (f.submanifold hr hs).inclusion


end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
