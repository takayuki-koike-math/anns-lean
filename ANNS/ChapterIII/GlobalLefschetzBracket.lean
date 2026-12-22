module

public import ANNS.ChapterIII.HarmonicLefschetz

/-! # ANNS III.2.126. The commutator on bundle-valued forms of fixed bidegree -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open Bidegree.FiberHodge
include h in
theorem down_up (hg : g.Kahler) {v : P.MixedForm U} (hv : P.ofDegree p q v.val) :
    lowerE g P U (wedgeE g P U v) - wedgeE g P U (lowerE g P U v) =
      ((n : ℂ) - p - q) • v := by
  apply normal_test g h hg
  intro a h0 hn i
  let G := a.val.baseMetric g
  let w := v.val a i
  have hl (f : Local a.val.domain) :
      Bidegree.evaluate a.val.domain 0 (Natural.up.localOp G f) =
        L a.val.dim (Bidegree.evaluate a.val.domain 0 f) := by
    rw [Natural.local_apply _ _ _ h0,hn.value]
    rfl
  change Bidegree.evaluate _ 0 (Natural.down.localOp G (Natural.up.localOp G w) -
    Natural.up.localOp G (Natural.down.localOp G w)) =
    Bidegree.evaluate _ 0 (((n : ℂ) - p - q) • w)
  rw [map_sub,map_smul,eval_lower h0 hn,hl,hl,eval_lower h0 hn,Λ_L
    (evaluate_type (hv a.val a.property i) h0)]
  exact congrArg (fun t : ℕ ↦ ((t : ℂ) - p - q) • Bidegree.evaluate a.val.domain 0 w)
    (show a.val.dim = n from dim_target a.val.admitted h0.1 b)

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
