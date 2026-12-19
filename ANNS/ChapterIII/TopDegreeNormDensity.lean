module

public import ANNS.ChapterIII.CanonicalFibreChange
public import ANNS.ChapterIII.PointDensityComparison

/-! # ANNS III.2.110. The norm-density comparison on the actual fibres and equality in bidegree (n,0) -/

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

theorem center_point (v w : P.MixedForm ⊤) (x : X) :
    point g h v w x =
      fiber (g.val x) (evalM (atCenter P b x) r (h.M (Metric.center P b x).val))
        (values v (Metric.center P b x) (atCenter P b x))
        (values w (Metric.center P b x) (atCenter P b x)) := by
  rw [point_chart g h v w _ (Metric.center_mem P b x)]
  change pointPair g h v w (Metric.center P b x) (atCenter P b x) = _
  rw [pointPair,center_base g P x]

theorem formula_185 (he : Dominates g' g) (x : X) (v : Fibre g h n q x) :
    ratio g g' x * ‖changeFibre g h g' n q x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  obtain ⟨v,rfl⟩ := atFibre_onto g h n q x v
  rw [changeFibre_apply,atFibre_norm_sq,atFibre_norm_sq]
  exact formula_185_point g h g' he (test_degree v) x

theorem formula_185_eq (x : X) (v : Fibre g h n 0 x) :
    ratio g g' x * ‖changeFibre g h g' n 0 x v‖ ^ 2 = ‖v‖ ^ 2 := by
  obtain ⟨v,rfl⟩ := atFibre_onto g h n 0 x v
  rw [changeFibre_apply,atFibre_norm_sq,atFibre_norm_sq]
  have he : (g'.val x).det * point g' h v.val v.val x =
      (g.val x).det * point g h v.val v.val x := by
    rw [center_point,center_point]
    exact formula_185_zero (g.property.1 _) (g'.property.1 _) _
      (degree_center (test_degree v) b x) _
  rw [← Complex.re_ofReal_mul]
  rw [← ratio_det g g' x,mul_comm (ratio g g' x : ℂ),mul_assoc] at he
  exact congrArg Complex.re (mul_left_cancel₀ (g.property.1 x).det_pos.ne' he)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
