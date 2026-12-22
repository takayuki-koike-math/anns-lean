module

public import ANNS.ChapterIII.SerreMetricDual
public import ANNS.ChapterIII.BundleStarPairing
public import ANNS.ChapterIII.HodgeStokes

/-! # ANNS III.2.121. The conjugate-linear map to complementary forms on the dual bundle -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable {k l : ℕ} {K : Set X}

variable (h : P.Metric) (u v : P.Form U p q)

theorem metricDual_add :
    B.metricDual h (u+v) = B.metricDual h u + B.metricDual h v := by
  refine Form.point_ext fun c x hc hu i ↦ ?_
  simp only [Form.point_add,B.metricDual_point h _ c hc hu,dualValues,lower,
    map_add,smul_add,Finset.sum_add_distrib]

theorem metricDual_smul (z : ℂ) :
    B.metricDual h (z • u) = conj z • B.metricDual h u := by
  refine Form.point_ext fun c x hc hu i ↦ ?_
  simp only [Form.point_smul,B.metricDual_point h _ c hc hu,dualValues,lower,
    barAlg_smul,Finset.smul_sum,smul_comm (conj z)]

def beta (U : Opens X) (p q : ℕ) :
    P.Form U p q →ₗ⋆[ℂ] Q.Form U (n-p) (n-q) where
  toFun w := B.metricDual h (typedStar g P U p q w)
  map_add' u v := by rw [map_add,B.metricDual_add]
  map_smul' c v := by rw [map_smul,B.metricDual_smul]

theorem starred_point (a : P.Inside U) (z : a.val.domain) (i : Fin r) :
    Form.point (typedStar g P U p q u) a.val (a.val.e.symm z) i =
      metricHodge ((a.val.baseMetric g).m z) (values (P.asMixed U p q u) a z i) := by
  rw [Form.point_eq _ _ a.property (a.val.from_domain z.property)]
  unfold Display.atPoint
  rw [a.val.e.right_inv z.property.1]
  exact FiberHodge.operator_apply _ _ _ z.property

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
