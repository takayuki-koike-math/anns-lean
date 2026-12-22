module

public import ANNS.ChapterIII.GlueHodgeOperator

/-! # ANNS III.2.105. The complex-linear Hodge star on all E-valued forms, independent of the bundle metric -/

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

abbrev starE (g : Fundamental.Metric b) (P : Presentation A V r) (U : Opens X) :=
  symbol g Natural.star P U

abbrev unstarE (g : Fundamental.Metric b) (P : Presentation A V r) (U : Opens X) :=
  symbol g Natural.unstar P U

abbrev wedgeE (g : Fundamental.Metric b) (P : Presentation A V r) (U : Opens X) :=
  symbol g Natural.up P U

abbrev lowerE (g : Fundamental.Metric b) (P : Presentation A V r) (U : Opens X) :=
  symbol g Natural.down P U

variable {P U}

theorem star_val (v : P.MixedForm U) (a : P.Inside U) (i : Fin r) :
    (starE g P U v).val a i = FiberHodge.operator (a.val.baseMetric g) smooth_hodge (v.val a i) := rfl

theorem inverse_left (v : P.MixedForm U) :
    unstarE g P U (starE g P U v) = v :=
  Subtype.ext (funext fun a ↦ funext fun i ↦ operator_left (a.val.baseMetric g) (v.val a i))

theorem inverse_right (v : P.MixedForm U) :
    starE g P U (unstarE g P U v) = v :=
  Subtype.ext (funext fun a ↦ funext fun i ↦ operator_right (a.val.baseMetric g) (v.val a i))

def starIso (g : Fundamental.Metric b) (P : Presentation A V r) (U : Opens X) :
    P.MixedForm U ≃ₗ[ℂ] P.MixedForm U where
  toLinearMap := starE g P U
  invFun := unstarE g P U
  left_inv := inverse_left g
  right_inv := inverse_right g

theorem star_type {v : P.MixedForm U} (hv : P.ofDegree p q v.val) :
    P.ofDegree (n-q) (n-p) (starE g P U v).val := by
  intro a ha i
  apply type_of_evaluate
  intro z hz
  have he := dim_target a.admitted hz.1 b
  have hu := evaluate_type (operator_type (a.baseMetric g) (hv a ha i)) hz
  change ofType (a.dim-q) (a.dim-p) _ at hu
  subst n
  exact hu

def typedStar (g : Fundamental.Metric b) (P : Presentation A V r) (U : Opens X)
    (p q : ℕ) : P.Form U p q →ₗ[ℂ] P.Form U (n-q) (n-p) where
  toFun v := ⟨_,(starE g P U (P.asMixed U p q v)).property,star_type g
    (v := P.asMixed U p q v) v.property.2⟩
  map_add' v w := Form.ext fun a h i ↦
    (Natural.star.localOp (a.baseMetric g)).map_add (v.val ⟨a,h⟩ i) (w.val ⟨a,h⟩ i)
  map_smul' z v := Form.ext fun a h i ↦
    (Natural.star.localOp (a.baseMetric g)).map_smul z (v.val ⟨a,h⟩ i)

theorem star_square {v : P.MixedForm U} (hv : P.ofDegree p q v.val) :
    starE g P U (starE g P U v) = (-1:ℂ)^(p+q) • v :=
  Subtype.ext (funext fun a ↦ funext fun i ↦
    operator_square (a.val.baseMetric g) (hv a.val a.property i))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
