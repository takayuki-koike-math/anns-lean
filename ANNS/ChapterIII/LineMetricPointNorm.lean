module

public import ANNS.ChapterIII.IncreasingLineMetrics

/-! # ANNS III.2.113. Exact change of the point pairing for line-valued forms -/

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

theorem point_scale_chart (u v : P.MixedForm ⊤) (a : P.Inside ⊤) (z : a.val.domain) :
    pointPair g k u v a z =
      (h.ratio k (a.val.e.symm z) : ℂ) * pointPair g h u v a z := by
  have he (i j : Fin 1) : (k.M a.val i j).val z =
      (h.ratio k (a.val.e.symm z) : ℂ) * (h.M a.val i j).val z := by
    rw [Metric.M,Metric.M,Matrix.transpose_apply,Matrix.transpose_apply,k.gram_apply,h.gram_apply,
      h.rescale k,h.exp_psi]
  simp only [pointPair,fiber,evalM_apply,he,mul_assoc,Finset.mul_sum]

theorem point_scale (u v : P.MixedForm ⊤) (x : X) :
    point g k u v x = (h.ratio k x : ℂ) * point g h u v x := by
  obtain ⟨a,hx⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  rw [point_chart g k u v a hx,point_chart g h u v a hx,point_scale_chart g h k]
  rw [a.val.e.left_inv (a.val.source hx)]

theorem point_scale_re (u v : P.MixedForm ⊤) (x : X) :
    (point g k u v x).re = h.ratio k x * (point g h u v x).re := by
  rw [point_scale g h k,Complex.re_ofReal_mul]

theorem lighter_test_norm {h k : P.Metric} (he : Lighter h k) (u : Tests P p q) (x : X) :
    ‖atFibre g h p q x u‖ ^ 2 ≤ ‖atFibre g k p q x u‖ ^ 2 := by
  rw [atFibre_norm_sq,point_scale_re g k h,← atFibre_norm_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (he x)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
