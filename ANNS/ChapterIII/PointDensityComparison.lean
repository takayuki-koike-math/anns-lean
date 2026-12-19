module

public import ANNS.ChapterIII.MetricDensityRatio
public import ANNS.ChapterIII.CanonicalBundlePairing
public import ANNS.ChapterIII.TangentCurvature

/-! # ANNS III.2.110. Transfer of (185) from matrices to the two Hermitian volume densities -/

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

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
variable (g' : Fundamental.Metric b)

theorem ratio_real_le (x : X) {u v : ℂ}
    (e : (g'.val x).det * v ≤ (g.val x).det * u) :
    ratio g g' x * v.re ≤ u.re := by
  rw [← det_real g,← det_real g'] at e
  rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (HodgeVolume.det_pos g _),mul_comm u.re]
  simpa only [Complex.re_ofReal_mul] using (Complex.le_def.mp e).1

def atCenter (P : Presentation A V r) (b : A.Pure n) (x : X) :
    (Metric.center P b x).val.domain :=
  ⟨_,Display.to_domain _ (Metric.center_mem P b x)⟩

theorem center_base (P : Presentation A V r) (x : X) :
    ((Metric.center P b x).val.baseMetric g).m (atCenter P b x) =
      g.val x := by
  change baseEntries g (b.coord x) (b.coord x x) = _
  rw [baseEntries_eq,b.matrix_self]

theorem degree_center {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val)
    (b : A.Pure n) (x : X) (j : Fin r) :
    ofType p q (values v (Metric.center P b x) (atCenter P b x) j) :=
  evaluate_type (hv _ (Metric.center P b x).property j) (atCenter P b x).property

theorem formula_185_point (he : Dominates g' g) {v : P.MixedForm ⊤}
    (hv : P.ofDegree n q v.val) (x : X) :
    ratio g g' x * (point g' h v v x).re ≤ (point g h v v x).re := by
  apply ratio_real_le
  let a := Metric.center P b x
  let z := atCenter P b x
  change (g'.val x).det * point g' h v v x ≤ (g.val x).det * point g h v v x
  rw [point_chart _ _ _ _ _ (Metric.center_mem P b x),point_chart _ _ _ _ _ (Metric.center_mem P b x)]
  change (g'.val x).det * pointPair g' h v v a z ≤ (g.val x).det * pointPair g h v v a z
  rw [pointPair,pointPair]
  unfold a z
  rw [center_base g' P x,center_base g P x]
  exact formula_185_array (g.property.1 _) (g'.property.1 _) (he x)
    (h.eval_posDef _ _) (degree_center hv b x)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
