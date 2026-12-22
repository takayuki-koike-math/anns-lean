module

public import ANNS.ChapterIII.PlaneCurveLocus
public import ANNS.ChapterIII.CurveDegreePull

/-! # ANNS Exercise III.3. Comparison of degrees on a prime and on its embedded Riemann surface -/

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

open Cartier.Pullback Cartier.Puncture

theorem regular_homeo : (f.curve hd).atlas.Regular (f.riemann hr hs) (f.toLocus hd hs) :=
  ((f.submanifold hr hs).regular_iff _).mpr (Atlas.regular_of_morphism (f.curve hd).map)

def comparison : Branch (f.riemann hr hs).object :=
  { f.curve hd with map := Atlas.morphism (f.regular_homeo hd hr hs) }

theorem comp_incl : (f.comparison hd hr hs).map ≫ f.incl hr hs = (f.curve hd).map :=
  Functions.morphism_ext rfl

theorem comparison_onto (y : (f.curve hd).Y) :
    Surjective (sharp (f.comparison hd hr hs).map y) := by
  have h : Surjective (sharp (f.curve hd).map y) :=
    surj_source (res (f.prime hd) (compactPrime _)) y
      (f.smooth hs (f.active_prime hd) (Adjunction.param_mem (X:=ambient) (A:=standard 2)
        (pureStd 2) res (f.prime hd) (compactPrime _) y))
  rw [← f.comp_incl hd hr hs,sharp_comp] at h
  intro z
  obtain ⟨t,ht⟩ := h z
  exact ⟨_,ht⟩

theorem branch_degree [CompactSpace f.locus] [ConnectedSpace f.locus] (L : Picard.Classes R) :
    (f.curve hd).degree L = algebraicDegree (f.dim hr hs) (restrictLine (f.incl hr hs) L) := by
  rw [Branch.degree_eq,← f.comp_incl hd hr hs,Intersection.restrict_comp]
  exact Branch.bijective_degree (X:=TopCat.of f.locus) (f.dim hr hs) (f.comparison hd hr hs)
    (f.toLocus hd hs).bijective (f.comparison_onto hd hr hs) _


end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
