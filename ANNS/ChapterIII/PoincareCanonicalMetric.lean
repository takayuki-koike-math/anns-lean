module

public import ANNS.ChapterIII.PoincareDescent
public import ANNS.ChapterIII.CanonicalTransition

/-! # ANNS v1.2 p.516. The dual metric on the canonical bundle in dimension one -/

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


def dz (i : X) : (canonical b).data.Display :=
  (canonical b).data.display ⟨1,b.coord i⟩ (b.admitted i) ((canonical b).data.localFrame i)

theorem dz_base (i x : X) : x ∈ (dz b i).base ↔ x ∈ (b.coord i).source :=
  ⟨fun h ↦ h.1,fun h ↦ ⟨h,h⟩⟩

theorem dz_domain (i : X) (z : H 1) : z ∈ (dz b i).domain ↔ z ∈ (b.coord i).target :=
  ⟨fun h ↦ h.1,fun h ↦ ⟨h,(dz_base b i _).mpr ((b.coord i).map_target h)⟩⟩

theorem dz_change {i j x : X} (hi : x ∈ (b.coord i).source) (hj : x ∈ (b.coord j).source) :
    (dz b i).coefficient (dz b j) 0 0 x =
      (curveDisplay b j).coefficient (curveDisplay b i) 0 0 x := by
  refine (Metric.native_coeff (L:=(canonical b).data) i j hi hj).trans ?_
  rw [canonical_transition b i j hi hj,curve_coeff b hi hj,← b.velocity_matrix]
  simp [Matrix.mulVec,dotProduct]

variable (g : (bundle b).data.Metric)

/-- The tangent coefficient is a squared norm, so its reciprocal is the
squared norm of the dual coordinate frame. -/
def reciprocal : Metric.NormData (canonical b).data X where
  chart := dz b
  value i x := (g.lengthSq (curveDisplay b i) x)⁻¹
  cover x := ⟨x,(dz_base _ _ _).mpr (b.mem x)⟩
  pos i x hx := inv_pos.mpr (g.lengthSq_pos (curveDisplay b i) hx)
  smooth i := (g.smooth_lengthSq (curveDisplay b i)).inv
    (fun _ hw ↦ (g.lengthSq_pos _ ((curveDisplay b i).from_domain hw)).ne')
  change i j x hi hj := by
    rw [dz_change b (i:=i) (j:=j) hi.1 hj.1]
    have he := g.lengthSq_change (curveDisplay b j) (curveDisplay b i) hj
    have hi' := (g.lengthSq_pos (curveDisplay b i) hi).ne'
    have hj' := (g.lengthSq_pos (curveDisplay b j) hj).ne'
    field_simp
    exact he.trans (mul_comm _ _)

def dualMetric : (canonical b).data.Metric := (reciprocal b g).metric

theorem dual_length {i x : X} (hx : x ∈ (b.coord i).source) :
    (dualMetric b g).lengthSq (dz b i) x = (g.lengthSq (curveDisplay b i) x)⁻¹ :=
  (reciprocal b g).length i ((dz_base _ _ _).mpr hx)

theorem dual_weight {i x : X} (hx : x ∈ (b.coord i).source) :
    (dualMetric b g).weight (dz b i) x = -g.weight (curveDisplay b i) x := by
  rw [Metric.weight,Metric.weight,dual_length b g hx,Real.log_inv]

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
