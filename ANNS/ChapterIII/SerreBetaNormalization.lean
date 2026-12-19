module

public import ANNS.ChapterIII.SerreBeta
public import ANNS.ChapterIII.SerreStarSwap
public import ANNS.ChapterIII.SerreContraction

/-! # ANNS III.2.121. Pointwise normalization of the Serre form against the Hodge inner product -/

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

theorem beta_column (a : P.Inside U) (z : a.val.domain) (j : Fin r) :
    Bidegree.evaluate a.val.domain z ((B.beta g h U p q u).val (B.inside a) j) =
      ∑ i, evalM z r (h.M a.val) i j •
        barAlg _ (metricHodge ((a.val.baseMetric g).m z) (values (P.asMixed U p q u) a z i)) := by
  have he := B.metricDual_frame h (typedStar g P U p q u) a.val
    (a.val.from_domain z.property) (a.property (a.val.from_domain z.property)) j
  rw [Form.point_eq _ (B.display a.val) (B.inside a).property (a.val.from_domain z.property),
    Display.atPoint,lower] at he
  change Bidegree.evaluate a.val.domain (a.val.e (a.val.e.symm z))
    ((B.beta g h U p q u).val (B.inside a) j) = _ at he
  rw [a.val.e.right_inv z.property.1] at he
  simp only [he,h.M_value,starred_point g u a z]

theorem beta_normalization (a : P.Inside U) (z : a.val.domain) :
    Bidegree.evaluate a.val.domain z ((B.wedge (B.beta g h U p q u) v).val a) =
      Bidegree.evaluate a.val.domain z ((h.pair (starE g P U (P.asMixed U p q v))
        (P.asMixed U p q u)).val a) := by
  simp only [pair_star_expansion,wedge,localWedge,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wedge_eval,B.beta_column g h u,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc]
  exact congrArg (_ • ·) (conjugate_star_product ((a.val.baseMetric g).pos _ z.property)
    (evaluate_type (u.property.2 _ a.property i) z.property)
    (evaluate_type (v.property.2 _ a.property j) z.property))

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
