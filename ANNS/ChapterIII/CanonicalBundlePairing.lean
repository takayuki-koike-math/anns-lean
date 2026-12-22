module

public import ANNS.ChapterIII.TopDegreeDensity

/-! # ANNS III.2.(182). The scalar pairing formula, without a holomorphicity or support condition -/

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
open MeasureTheory
variable {K : Set X}

variable (h : P.Metric)

theorem top_values {v : P.MixedForm U} (hv : P.ofDegree n q v.val)
    (a : P.Inside U) (z : a.val.domain) (i : Fin r) (b : A.Pure n) :
    ofType a.val.dim q (values v a z i) := by
  have ht : ofType n q (values v a z i) := evaluate_type (hv _ a.property i) z.property
  have hd : a.val.dim = n := dim_target a.val.admitted z.property.1 b
  rwa [← hd] at ht

theorem scalar_pair_values (v w : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    Bidegree.evaluate a.val.domain z ((h.pair v w).val a) =
      ∑ j,∑ i,evalM z r (h.M a.val) i j •
        (values v a z j * barAlg a.val.dim (values w a z i)) := by
  rw [h.pair_formula,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wedge_eval,wedge_eval,scalar_eval,smul_mul_assoc,one_mul,smul_mul_assoc,
    show Bidegree.evaluate a.val.domain z (cbar a.val.domain (w.val a i)) =
      barAlg a.val.dim (values w a z i) from evaluate_bar z.val (w.val a i)]
  rfl

/-- Formula (182) in the coordinate top exterior power. The Gram matrix is
the actual matrix of the bundle metric, with no choice of a unitary frame. -/
theorem formula_182 {v : P.MixedForm U} (hv : P.ofDegree n 0 v.val)
    (a : P.Inside U) (z : a.val.domain) :
    pointPair g h v v a z • (((a.val.baseMetric g).m z).det • Bidegree.volume a.val.dim) =
      Complex.I ^ (n*n) • Bidegree.evaluate a.val.domain z ((h.pair v v).val a) := by
  rw [← pair_star g h hv hv,pair_star_expansion,scalar_pair_values,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [canonical_metric_star ((a.val.baseMetric g).pos z z.property) (top_values hv a z j b),
    smul_mul_assoc,smul_comm,← show a.val.dim = n from dim_target a.val.admitted z.property.1 b]

theorem top_metric_independent (g' : Fundamental.Metric b)
    {v : P.MixedForm U} (hv : P.ofDegree n 0 v.val) (a : P.Inside U) (z : a.val.domain) :
    ((a.val.baseMetric g).m z).det * pointPair g h v v a z =
      ((a.val.baseMetric g').m z).det * pointPair g' h v v a z := by
  rw [pointPair,pointPair,top_det_cancel ((a.val.baseMetric g).pos z z.property) _
      (fun i ↦ top_values hv a z i b),
    top_det_cancel ((a.val.baseMetric g').pos z z.property) _ (fun i ↦ top_values hv a z i b)]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
