module

public import ANNS.ChapterIII.BundleStarPairing

/-! # ANNS III.2.105. The actual pointwise adjoint and uniqueness at every base point -/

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

theorem point_nonneg (v : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    0 ≤ pointPair g h v v a z :=
  fiber_nonneg ((a.val.baseMetric g).pos _ z.property) (h.eval_posDef a.val z) _

theorem point_pos (v : P.MixedForm U) (a : P.Inside U) (z : a.val.domain)
    (hv : values v a z ≠ 0) : 0 < pointPair g h v v a z :=
  fiber_pos ((a.val.baseMetric g).pos _ z.property) (h.eval_posDef a.val z) hv

theorem point_orthogonal {v w : P.MixedForm U} (hv : P.ofDegree p q v.val)
    (hw : P.ofDegree m k w.val) (he : (p,q) ≠ (m,k)) (a : P.Inside U) (z : a.val.domain) :
    pointPair g h v w a z = 0 :=
  fiber_orthogonal _ _ (fun j ↦ evaluate_type (hv _ a.property j) z.property)
    (fun j ↦ evaluate_type (hw _ a.property j) z.property) he

theorem lambda_adjoint (v w : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    pointPair g h (lowerE g P U v) w a z =
      pointPair g h v ((omegaForm g P U).wedge w) a z := by
  rw [← wedge_eq,pointPair,pointPair,lowerE,wedgeE,symbol_values,symbol_values]
  exact fiber_lower ((a.val.baseMetric g).pos _ z.property) _ _ _

theorem lambda_unique {v u : P.MixedForm U} (e : ∀ w : P.MixedForm U,
    ∀ a : P.Inside U,∀ z : a.val.domain,
      pointPair g h u w a z = pointPair g h v ((omegaForm g P U).wedge w) a z) :
    u = (starIso g P U).symm ((omegaForm g P U).wedge (starIso g P U v)) := by
  rw [← lambda_eq]
  apply Subtype.ext
  funext a i
  apply Bidegree.evaluate_ext
  intro z hz
  let Z : a.val.domain := ⟨z,hz⟩
  let t := lowerE g P U v
  have ht : pointPair g h u (u-t) a Z = pointPair g h t (u-t) a Z :=
    (e _ a Z).trans (lambda_adjoint g h v _ _ _).symm
  have he : values (u-t) a Z = 0 := by
    by_contra hn
    have hp := point_pos g h (u-t) a Z hn
    have hs : values (u-t) a Z = values u a Z - values t a Z :=
      funext fun j ↦ map_sub _ (u.val a j) (t.val a j)
    unfold pointPair at ht hp
    have hw := fiber_sub ((a.val.baseMetric g).m Z) (evalM Z r (h.M a.val))
      (values u a Z) (values t a Z) (values (u-t) a Z)
    rw [← hs,ht,sub_self] at hw
    exact hp.ne' hw
  apply sub_eq_zero.mp
  exact (map_sub (Bidegree.evaluate a.val.domain z) (u.val a i) (t.val a i)).symm.trans
    (congrFun he i)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
