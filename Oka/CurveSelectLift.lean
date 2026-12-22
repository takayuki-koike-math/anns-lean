module

public import Oka.CurveSelectFormula
public import Oka.AnalyticFiltrationPieceDimension
public import Oka.AnalyticSpaceNormalizationDimension
public import Oka.NormalizeNormalDomain
public import Oka.SmoothLocusPoint

/-! Lift the point on a one-dimensional germ to a branch of dimension one in its analytic normalization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 137000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

structure NormalPoint (Z : AnalyticSpace) (z : Z) : Prop where
  domain : ∀ w, IsDomain (Z.LocalRing w)
  normal : ∀ w, IsIntegrallyClosed (Z.LocalRing w)
  dim : localDim Z.A univ z = 1

theorem NormalPoint.krull (h : NormalPoint X p) : ringKrullDim (X.LocalRing p) = 1 :=
  (SmoothLocus.dimension p).symm.trans h.dim

theorem NormalPoint.reduced (h : NormalPoint X p) (x : X) : IsReduced (X.LocalRing x) :=
  let _ := h.domain x
  inferInstance

theorem lift_point (h : localDim X.A univ p = 1) :
    ∃ (Z : AnalyticSpace) (j : Z ⟶ X) (z : Z), NormalPoint Z z ∧ j.base z = p ∧
      (Fiber j.base p).Finite := by
  obtain ⟨w,u,d⟩ := (Normalization.branch_max X.atlas p).1
  let Z := Normalization.space X.atlas
  let j : Z ⟶ X := Normalization.map X.atlas ≫ redMap X
  refine ⟨Z,j,w,⟨fun y => ?_,fun y => ?_,d.trans h⟩,u,(Normalization.finite X.atlas).finite p⟩
  · exact (Normalize.normalized_domain X.atlas y).1
  · exact (Normalize.normalized_domain X.atlas y).2
end Oka.Grauert.AnalyticSpace.CurveSelection
