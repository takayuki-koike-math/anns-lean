module

public import ANNS.ChapterIII.ClosedTestProjection

/-! # ANNS III.2.113. The exact energy lost by a projected test between two line metrics -/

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

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {h k l} {e : Lighter h k} {f : Lighter h l} (d : Lighter k l)
    {v : Tests P p (q+1)} {w : L2Forms g k p (q+1)} {z : L2Forms g l p (q+1)}

theorem Projects.cross (hw : Projects g e v w) (hz : Projects g f v z) :
    ⟪w,lowerL2 g d p (q+1) z⟫_ℂ = ⟪z,z⟫_ℂ := by
  rw [hw.pair _ ((lowerL2_closed g d z).mpr hz.closed),lowerL2_trans,hz.pair _ hz.closed]

theorem Projects.decrement (hw : Projects g e v w) (hz : Projects g f v z) :
    ‖lowerL2 g d p (q+1) z - w‖ ^ 2 + (‖z‖ ^ 2 - ‖lowerL2 g d p (q+1) z‖ ^ 2) =
      ‖w‖ ^ 2 - ‖z‖ ^ 2 := by
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),hw.cross g d hz,inner_self_eq_norm_sq]
  ring

include d in
theorem Projects.decreases (hw : Projects g e v w) (hz : Projects g f v z) :
    ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [← sub_nonneg,← hw.decrement g d hz]
  exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lowerL2 g d z) 2))

theorem Projects.norm (hw : Projects g e v w) : ‖w‖ ≤ ‖embed g h p (q+1) v‖ := by
  have he := congrArg (fun t : ℂ ↦ t.re) (hw.pair w hw.closed)
  have hh : ‖w‖ ^ 2 ≤ ‖embed g h p (q+1) v‖ * ‖w‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact he.trans_le ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_lowerL2 g e w) (norm_nonneg _))))
  nlinarith [norm_nonneg (embed g h p (q+1) v)]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
