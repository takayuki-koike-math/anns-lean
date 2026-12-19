module

public import ANNS.ChapterIII.BundleLefschetz
public import ANNS.ChapterIII.TensorMetricAdjoint
public import ANNS.ChapterIII.BundleMetricPair
public import ANNS.ChapterIII.MetricPositive

/-! # ANNS III.2.105. The defining identity {∗u,v} = ⟨u,v⟩ dV on an actual Hermitian bundle -/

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

variable {P U} (h : P.Metric)

def values (v : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) : Coeff a.val.dim r :=
  fun j ↦ Bidegree.evaluate a.val.domain z (v.val a j)

def pointPair (g : Fundamental.Metric b) (h : P.Metric) (v w : P.MixedForm U)
    (a : P.Inside U) (z : a.val.domain) : ℂ :=
  fiber ((a.val.baseMetric g).m z) (evalM z r (h.M a.val)) (values v a z) (values w a z)

theorem symbol_values (F : Natural) (v : P.MixedForm U) (a : P.Inside U)
    (z : a.val.domain) :
    values (symbol g F P U v) a z = F.act ((a.val.baseMetric g).m z) ∘ values v a z :=
  funext fun _ ↦ F.local_apply (a.val.baseMetric g) _ z.property

theorem pair_star_expansion (v w : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    Bidegree.evaluate a.val.domain z ((h.pair (starE g P U v) w).val a) =
      ∑ j,∑ i,evalM z r (h.M a.val) i j •
        (metricHodge ((a.val.baseMetric g).m z) (values v a z j) *
          barAlg a.val.dim (values w a z i)) := by
  rw [h.pair_formula,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wedge_eval,wedge_eval,scalar_eval,smul_mul_assoc,one_mul,smul_mul_assoc,star_val,
    FiberHodge.operator_apply _ _ _ z.property,
    show Bidegree.evaluate a.val.domain z (cbar a.val.domain (w.val a i)) =
      barAlg a.val.dim (values w a z i) from evaluate_bar z.val (w.val a i)]
  rfl

theorem pair_star {v w : P.MixedForm U} (hv : P.ofDegree p q v.val)
    (hw : P.ofDegree p q w.val) (a : P.Inside U) (z : a.val.domain) :
    Bidegree.evaluate a.val.domain z ((h.pair (starE g P U v) w).val a) =
      pointPair g h v w a z • (((a.val.baseMetric g).m z).det • volume a.val.dim) := by
  rw [pair_star_expansion,pointPair,fiber,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [metricHodge_wedge _ (show ofType p q (values v a z j) from
        evaluate_type (hv _ a.property j) z.property)
      (show ofType p q (values w a z i) from evaluate_type (hw _ a.property i) z.property),
    mul_smul]

theorem pair_density (v w : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    density a.val.dim (Bidegree.evaluate a.val.domain z ((h.pair (starE g P U v) w).val a)) =
      ((a.val.baseMetric g).m z).det * pointPair g h v w a z := by
  simp only [pair_star_expansion,map_sum,map_smul,smul_eq_mul,metricHodge_pair,
    pointPair,fiber,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
