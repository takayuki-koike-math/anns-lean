module

public import ANNS.ChapterIII.CentralLineEnergy
public import ANNS.ChapterIII.CanonicalFibreChange

/-! # ANNS III.2.110. The two pointwise inverse equations compared in one local frame -/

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

variable (g' : Fundamental.Metric b)

theorem central_equation {u v : Tests P p q} {x : X}
    (he : atA g h p q x (atFibre g h p q x v) = atFibre g h p q x u) :
    lineOperator (g.val x) (centralCurvature h b x) (centralValue v.val b x) =
      centralValue u.val b x := by
  rw [atA_apply] at he
  have ht := atFibre_eq_iff g h (testA g h p q v) u (Metric.center P b x) (atCenter P b x)
  rw [show (Metric.center P b x).val.e.symm (atCenter P b x) = x from
    (b.coord x).left_inv (b.mem x)] at ht
  rw [← central_nakano]
  exact congrFun (ht.mp he) 0

theorem inverse_pair_decreases (hp : h.IsPositive) (hle : Dominates g' g)
    {u v w : Tests P n (q+1)} {x : X}
    (he : atA g h n (q+1) x (atFibre g h n (q+1) x v) = atFibre g h n (q+1) x u)
    (hf : atA g' h n (q+1) x (atFibre g' h n (q+1) x w) = atFibre g' h n (q+1) x u) :
    (g'.val x).det * point g' h w.val u.val x ≤ (g.val x).det * point g h v.val u.val x := by
  rw [point_central,point_central,mul_left_comm,mul_left_comm (g.val x).det]
  exact mul_le_mul_of_nonneg_left (inverse_comparison (g.property.1 _) (g'.property.1 _)
    (hle x) (centralCurvature_pos h hp b x).posSemidef (degree_center (test_degree v) b x 0)
    (degree_center (test_degree w) b x 0) (central_equation g h he) (central_equation g' h hf))
      (centralWeight_pos h b x).le

theorem inverse_pair_equal (hp : h.IsPositive)
    {u v w : Tests P n 1} {x : X}
    (he : atA g h n 1 x (atFibre g h n 1 x v) = atFibre g h n 1 x u)
    (hf : atA g' h n 1 x (atFibre g' h n 1 x w) = atFibre g' h n 1 x u) :
    (g'.val x).det * point g' h w.val u.val x = (g.val x).det * point g h v.val u.val x := by
  rw [point_central,point_central,mul_left_comm,mul_left_comm (g.val x).det]
  exact congrArg (centralWeight h b x * ·) (inverse_equality (g.property.1 _) (g'.property.1 _)
    (centralCurvature_pos h hp b x).isHermitian (degree_center (test_degree v) b x 0)
    (degree_center (test_degree w) b x 0) (central_equation g h he) (central_equation g' h hf))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
