module

public import ANNS.ChapterIII.SerreBetaNormalization
public import ANNS.ChapterIII.UnitaryHarmonicSum

/-! # ANNS III.2.124. The anti-linear metric map is coefficientwise conjugation in an orthonormal frame -/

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
open IsUnitaryFlat
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable (u : P.IsUnitaryFlat) (w : Q.IsUnitaryFlat) (h : P.Metric) (m : Q.Metric)


def ConjugateAt (a : P.Inside U) (v : P.MixedForm U) (y : Q.MixedForm U) : Prop :=
  ∀ i, y.val (B.inside a) i = cbar a.val.domain (v.val a i)

theorem dual_column (v : P.Form U p q) (a : P.Inside U) (z : a.val.domain) (j : Fin r) :
    Bidegree.evaluate a.val.domain z ((B.metricDual h v).val (B.inside a) j) =
      ∑ i, evalM z r (h.M a.val) i j •
        barAlg _ (Bidegree.evaluate a.val.domain z (v.val a i)) := by
  have hz := a.val.from_domain z.property
  have he := B.metricDual_frame h v a.val hz (a.property hz) j
  rw [Form.point_eq _ (B.display a.val) (B.inside a).property hz,
    Display.atPoint,lower] at he
  change Bidegree.evaluate a.val.domain (a.val.e (a.val.e.symm z))
    ((B.metricDual h v).val (B.inside a) j) = _ at he
  rw [a.val.e.right_inv z.property.1] at he
  simp only [he,h.M_value,Form.point_eq v a.val a.property hz,
    Display.atPoint,a.val.e.right_inv z.property.1]

theorem conjugate_at (v : P.Form U p q) {a : P.Inside U} (ha : h.M a.val = 1) :
    B.ConjugateAt a (P.asMixed U p q v) (Q.asMixed U q p (B.metricDual h v)) := by
  intro j
  apply Bidegree.evaluate_ext
  intro z hz
  change Bidegree.evaluate a.val.domain z ((B.metricDual h v).val (B.inside a) j) =
    Bidegree.evaluate a.val.domain z (barField (barScalar _) (v.val a j))
  rw [B.dual_column h v a ⟨z,hz⟩,ha,map_one,evaluate_bar]
  simp [Matrix.one_apply]

theorem star_cbar {D : Opens (H n)} (G : BaseMetric D) (v : Local D) :
    FiberHodge.operator G smooth_hodge (cbar D v) =
      cbar D (FiberHodge.operator G smooth_hodge v) := by
  apply Bidegree.evaluate_ext
  intro z hz
  change Bidegree.evaluate D z (FiberHodge.operator G smooth_hodge (barField (barScalar D) v)) =
    Bidegree.evaluate D z (barField (barScalar D) (FiberHodge.operator G smooth_hodge v))
  rw [evaluate_bar,FiberHodge.operator_apply _ _ _ hz,FiberHodge.operator_apply _ _ _ hz,
    evaluate_bar,metricHodge_bar (G.pos z hz)]

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
