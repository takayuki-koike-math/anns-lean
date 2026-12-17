module

public import ANNS.ChapterIII.AnalyticLifts

/-! # ANNS III.2.22. Curvature primitives on all members and edges of the refinement -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

namespace LogCover

variable {L} (C : L.LogCover)

variable (h : L.Metric)

def primitive (i : C.I) : L.RealForms (C.W i) 1 :=
  L.realRes 1 (C.subordinate i) (h.beta (C.chart i))

def edgeReal (t : Fin 2 → C.I) : L.RealForms (C.pair t) 0 :=
  (C.holomorphic t).real.zeroForm

theorem d_primitive (i : C.I) :
    L.realD (C.W i) 1 (C.primitive h i) = L.realRes 2 le_top (h.chernReal ⊤) := by
  rw [primitive,← L.realRes_d,h.beta_d,h.chern_restrict,h.chern_restrict]

theorem primitive_difference (t : Fin 2 → C.I) :
    L.realRes 1 (show C.pair t ≤ C.W (t 0) from fun _ hx ↦ hx 0) (C.primitive h (t 0)) -
    L.realRes 1 (show C.pair t ≤ C.W (t 1) from fun _ hx ↦ hx 1) (C.primitive h (t 1)) =
      L.realD (C.pair t) 0 (C.edgeReal t) :=
  h.beta_change (U := C.pair t) (C.chart (t 0)) (C.chart (t 1))
    (fun _ hx ↦ C.subordinate _ (hx 0)) (fun _ hx ↦ C.subordinate _ (hx 1))
    (C.holomorphic t) (C.lift_value t)

end LogCover


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
