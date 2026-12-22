module

public import ANNS.ChapterIII.PoincareCanonicalMetric

/-! # ANNS v1.2 p.516. The canonical curvature is the negative of the tangent curvature -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ANNS.ChapterIII.Uniformization (unit inside center flip flip_zero flip_self flip_flip
  flip_mem flip_analytic denominator)

open ComplexTangent Atlas Tangent FubiniStudy
open Hypersurface (plane)

open HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)


variable (g : (bundle b).data.Metric) (i : X)

theorem dual_phi :
    (dualMetric b g).φ (dz b i) = -g.φ (curveDisplay b i) := by
  apply scalar_ext
  intro z hz
  change ((dualMetric b g).φ (dz b i)).val z = -(g.φ (curveDisplay b i)).val z
  rw [(dualMetric b g).phi_apply _ ⟨z,hz⟩,g.phi_apply (curveDisplay b i) ⟨z,hz⟩]
  have he := dual_weight b g ((b.coord i).map_target ((dz_domain b i z).mp hz))
  exact (congrArg Complex.ofReal he).trans (Complex.ofReal_neg _)

theorem dual_theta :
    (dualMetric b g).lineTheta (dz b i) = -g.lineTheta (curveDisplay b i) := by
  rw [Metric.lineTheta_partial,Metric.lineTheta_partial,Metric.localWeight,
    dual_phi,map_neg,map_neg,map_neg]
  rfl

theorem dual_curvature (z : H 1) :
    evaluate (dz b i).domain z (Complex.I • (dualMetric b g).lineTheta (dz b i)) =
    -evaluate (curveDisplay b i).domain z (Complex.I • g.lineTheta (curveDisplay b i)) := by
  rw [dual_theta,smul_neg,map_neg]
  rfl

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
