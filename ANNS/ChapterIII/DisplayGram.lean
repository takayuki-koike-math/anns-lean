module

public import ANNS.ChapterIII.ChartDensityRead

/-! # ANNS III.2.107. Smoothness of the metric matrix on any constant exterior tensors -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

def sesqui (A : OneOne.Mat m) (M : OneOne.Mat r) :
    Coeff m r →ₗ[ℂ] Coeff m r →ₗ⋆[ℂ] ℂ where
  toFun v := {
    toFun := fiber A M v
    map_add' u w := by
      simp only [fiber,Pi.add_apply,metricGram,gram_add',mul_add,Finset.sum_add_distrib]
    map_smul' c w := by
      simp only [fiber,Pi.smul_apply,metricGram,gram_smul',smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _ }
  map_add' v u := by
    ext w : 1
    change fiber _ _ (v+u) w = fiber _ _ v w + fiber _ _ u w
    simp only [fiber,Pi.add_apply,metricGram,map_add,gram_add,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    ext w : 1
    change fiber A M (c • v) w = c * fiber A M v w
    simp only [fiber,Pi.smul_apply,metricGram,map_smul,gram_smul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

def entry (a : P.Inside ⊤) (z : H a.val.dim) :=
  sesqui ((a.val.baseMetric g).m z) (Matrix.of fun i j ↦ (h.M a.val i j).val z)

theorem entry_point (u v : P.MixedForm ⊤) (a : P.Inside ⊤) (z : a.val.domain) :
    point g h u v (a.val.e.symm z) =
      entry g h a z (values u a z) (values v a z) := point_at _ _ _ _ _ _

def constant (a : P.Inside ⊤) (v : Coeff a.val.dim r) : P.MixedForm a.val.base :=
  a.val.fromColumn (fun j ↦ (1 : Scalar a.val.domain) ⊗ₜ[ℂ] v j)

theorem constant_values (a : P.Inside ⊤) (v : Coeff a.val.dim r) (z : a.val.domain) :
    values (constant a v) ⟨a.val,le_rfl⟩ z = v := by
  funext i
  change Bidegree.evaluate a.val.domain z ((constant a v).val ⟨a.val,le_rfl⟩ i) = _
  rw [constant,a.val.fromColumn_apply,evaluate_basic]
  exact (congrArg (fun c : ℂ ↦ c • v i) (one_value z.property)).trans (one_smul _ _)

theorem entry_smooth (a : P.Inside ⊤) (v w : Coeff a.val.dim r) :
    ContDiffOn ℝ ∞ (fun z ↦ entry g h a z v w) a.val.domain := by
  refine (value_smooth g (h.pair (starE g P _ (constant a v)) (constant a w))
    ⟨a.val,le_rfl⟩).congr ?_
  intro z hz
  rw [Function.comp_apply,value_chart _ _ _ hz,pair_quotient _ _ _ _ _ ⟨z,hz⟩,
    pointPair,constant_values,constant_values]
  rfl

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
