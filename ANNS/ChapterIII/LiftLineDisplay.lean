module

public import ANNS.ChapterIII.PullbackFrames
public import ANNS.ChapterIII.LiftImmersion
public import ANNS.ChapterIII.LineNormDescent
public import ANNS.ChapterIII.CurvatureMetricCharts

/-! # ANNS III.2.119. Adapted frames for pulling a line metric to a local chart of the base -/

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


def original (P : Presentation A V 1) (F : Y → X) (y : Y) : P.Display :=
  P.display (A.chart (F y)) (A.admits_chart (F y)) (P.localFrame (P.cover (F y)).choose)

def lifted (P : Presentation A V 1) (u : IsLocalHomeomorph F) (y : Y) :=
  P.pullDisplay (Lift.projection A u) (original P F y) y

theorem lifted_mem (P : Presentation A V 1) (y : Y) :
    y ∈ (lifted P u y).base :=
  ⟨(Lift.atlas A u).mem _,A.mem _,(P.cover _).choose_spec⟩

theorem lifted_source (y : Y) {t : Y} (ht : t ∈ (lifted P u y).base) :
    F t ∈ (original P F y).base := ht.2

theorem lifted_coord (P : Presentation A V 1) (y t : Y) :
    (lifted P u y).e t = (original P F y).e (F t) := Lift.coord A u _ _

theorem lifted_near (y : Y) {z : H (lifted P u y).dim} (hz : z ∈ (lifted P u y).domain) :
    F ∘ (lifted P u y).e.symm =ᶠ[𝓝 z] (original P F y).e.symm := by
  have he := Lift.near A u ((lifted P u y).source ((lifted P u y).from_domain hz))
  change _ =ᶠ[𝓝 ((original P F y).e (F ((lifted P u y).e.symm z)))] _ at he
  rwa [← lifted_coord,(lifted P u y).e.right_inv hz.1] at he

theorem lifted_domain (y : Y) {z : H (lifted P u y).dim} (hz : z ∈ (lifted P u y).domain) :
    z ∈ (original P F y).domain := by
  have he := (original P F y).to_domain (lifted_source u y ((lifted P u y).from_domain hz))
  rwa [← lifted_coord,(lifted P u y).e.right_inv hz.1] at he

end LocalIsomorphism

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
