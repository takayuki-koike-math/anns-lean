module

public import ANNS.ChapterIII.TopDegreeDensities
public import ANNS.ChapterIII.LefschetzBidegrees
public import ANNS.ChapterIII.AdjointBidegrees

/-! # ANNS III.2.111. Moving a compact test form to the dual metric by the two Hodge stars -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
variable (g' : Fundamental.Metric b)

def move (v : P.MixedForm U) : P.MixedForm U :=
  unstarE g' P U (starE g P U v)

theorem move_star (v : P.MixedForm U) : starE g' P U (move g g' v) = starE g P U v :=
  inverse_right _ _

theorem move_back (v : P.MixedForm U) : move g' g (move g g' v) = v := by
  unfold move
  rw [inverse_right,inverse_left]

theorem move_type {v : P.MixedForm U} (hv : P.ofDegree p q v.val) :
    P.ofDegree p q (move g g' v).val := by
  by_cases e : n < p ∨ n < q
  · rw [degree_vanish b hv e,move,map_zero,map_zero]
    exact fun _ _ _ ↦ Submodule.zero_mem _
  have ht := unstar_type g' (star_type g hv)
  rw [show n - (n-p) = p by omega,show n - (n-q) = q by omega] at ht
  exact ht

theorem move_supported {v : P.MixedForm U} (hv : Supported v K) :
    Supported (move g g' v) K :=
  Supported.symbol g' (Supported.symbol g hv Natural.star) Natural.unstar

def moveTest (v : Tests P p q) : Tests P p q :=
  ⟨move g g' v.val,move_type g g' (test_degree v),by
    obtain ⟨K,hk,hv⟩ := test_compact v
    exact ⟨K,hk,move_supported g g' hv⟩⟩

theorem moveTest_val (v : Tests P p q) : (moveTest g g' v).val = move g g' v.val := rfl

theorem moveTest_back (v : Tests P p q) : moveTest g' g (moveTest g g' v) = v :=
  Subtype.ext (move_back g g' v.val)

theorem move_point (u v : P.MixedForm ⊤) (x : X) :
    (ratio g g' x : ℂ) * point g' h (move g g' u) v x = point g h u v x := by
  let a := Metric.center P b x
  let z := atCenter P b x
  have hp := pair_density g' h (move g g' u) v a z
  rw [move_star,pair_density g h u v a z] at hp
  rw [point_chart _ _ _ _ a (Metric.center_mem P b x),
    point_chart _ _ _ _ a (Metric.center_mem P b x)]
  apply mul_left_cancel₀ (g.property.1 x).det_pos.ne'
  rw [← mul_assoc,mul_comm (g.val x).det,ratio_det]
  unfold a z at hp
  rw [center_base g P x,center_base g' P x] at hp
  exact hp.symm

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
