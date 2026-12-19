module

public import ANNS.ChapterIII.LiftLineMetric

/-! # ANNS III.2.119. Positive curvature under restriction to a local isomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open Fundamental

namespace LocalIsomorphism
variable {F : Y → X} (u : IsLocalHomeomorph F)


theorem curvature (y : Y) :
    (metric h u).iCurvature (lifted P u y) y = h.iCurvature (original P F y) (F y) := by
  have hz := (lifted P u y).to_domain (lifted_mem u P y)
  have he := (metric h u).curvature_of_weight (lifted P u y) hz
    (h.weight (original P F y) ∘ (original P F y).e.symm) (weight h u y hz)
  have hw := h.curvature_of_weight (original P F y) (lifted_domain u y hz)
    (h.weight (original P F y) ∘ (original P F y).e.symm) EventuallyEq.rfl
  rw [Metric.iCurvature,Metric.iCurvature,← lifted_coord u P y y]
  exact he.trans hw.symm

theorem positive (hp : h.IsPositive) : (metric h u).IsPositive := by
  apply Metric.positive_of_cover
  intro y
  refine ⟨lifted P u y,lifted_mem u P y,?_⟩
  rw [curvature]
  exact hp _ _ (lifted_source u y (lifted_mem u P y))

end LocalIsomorphism

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
