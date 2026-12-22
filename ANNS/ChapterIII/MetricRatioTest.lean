module

public import ANNS.ChapterIII.LineMetricPointNorm
public import ANNS.ChapterIII.DualMetricTestPairing

/-! # ANNS III.2.113. Dual transfer of tests by the ratio of the line metrics -/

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

def ratioTest (v : Tests P p q) : Tests P p q :=
  scalarTest (ratio_smooth k h).complex p q v

theorem ratio_test_pair (v w : Tests P p q) :
    ⟪embed g k p q (ratioTest h k v),embed g k p q w⟫_ℂ =
      ⟪embed g h p q v,embed g h p q w⟫_ℂ := by
  rw [embed_inner,embed_inner,l2_symm,l2_symm g h,l2,l2]
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun x ↦ by
    rw [ratioTest,scalarTest_val,point_multiple,point_scale g k h]))

include g in
theorem ratio_test_back (v : Tests P p q) :
    ratioTest k h (ratioTest h k v) = v := by
  apply embed_injective g h p q
  apply ext_inner_right ℂ
  refine (embed_dense g h p q).induction ?_ ?_
  · rintro _ ⟨w,rfl⟩
    rw [ratio_test_pair,ratio_test_pair]
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)

theorem ratio_testB (v : Tests P p (q+1)) :
    testB g k p q (ratioTest h k v) = ratioTest h k (testB g h p q v) := by
  apply embed_injective g k p q
  apply ext_inner_right ℂ
  refine (embed_dense g k p q).induction ?_ ?_
  · rintro _ ⟨w,rfl⟩
    rw [adjoint_test_pair,ratio_test_pair,ratio_test_pair,adjoint_test_pair]
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
