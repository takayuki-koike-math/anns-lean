module

public import ANNS.ChapterIII.CanonicalCoordinateDisplay

/-! # ANNS v1.2 p.516. Reading the same canonical metric in an equivalent atlas -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2400
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

variable {X : Type} [TopologicalSpace X] {A B : Atlas X}
    {c d e : OpenPartialHomeomorph X (H 1)} {x : X}


variable (a : A.Pure 1) (b : B.Pure 1) (h : A.Equivalent B)
    (g : (canonical b).data.Metric) (i : X)

include h in
theorem admitted : A.Admits ⟨1,b.coord i⟩ :=
  (equivalent_iff.mp h _).mpr (b.admitted i)

def coordinateData : Metric.NormData (canonical a).data X where
  chart j := display a (admitted b h j)
  value j := g.lengthSq (PoincareDescent.dz b j)
  cover x := ⟨x,(base_iff a (admitted b h x)).mpr (b.mem x)⟩
  pos j _ hx := g.lengthSq_pos (PoincareDescent.dz b j) hx
  smooth j := g.smooth_lengthSq (PoincareDescent.dz b j)
  change j k x hj hk := by
    have e := g.lengthSq_change (PoincareDescent.dz b j) (PoincareDescent.dz b k)
      (show x ∈ _ from hj)
    rw [native_change b (i:=j) (j:=k) hj.1 hk.1] at e
    rw [display_change a (admitted b h j) (admitted b h k) hj.1 hk.1]
    exact e

def metric : (canonical a).data.Metric := (coordinateData a b h g).metric

theorem length (hx : x ∈ (b.coord i).source) :
    (metric a b h g).lengthSq (display a (admitted b h i)) x =
      g.lengthSq (PoincareDescent.dz b i) x :=
  (coordinateData a b h g).length i ((base_iff a (admitted b h i)).mpr hx)

theorem phi :
    (metric a b h g).φ (display a (admitted b h i)) = g.φ (PoincareDescent.dz b i) := by
  apply scalar_ext
  intro z hz
  have hp := (metric a b h g).phi_apply (display a (admitted b h i)) ⟨z,hz⟩
  have hq := g.phi_apply (PoincareDescent.dz b i) ⟨z,hz⟩
  have hl := length a b h g i
    ((b.coord i).map_target ((target_iff a (admitted b h i) z).mp hz))
  exact hp.trans ((congrArg (fun r ↦ ((-Real.log r : ℝ) : ℂ)) hl).trans hq.symm)

theorem theta :
    (metric a b h g).lineTheta (display a (admitted b h i)) =
      g.lineTheta (PoincareDescent.dz b i) := by
  rw [Metric.lineTheta_partial,Metric.lineTheta_partial,Metric.localWeight,phi]
  rfl

theorem curvature_eq (z : H 1) :
    evaluate (display a (admitted b h i)).domain z
        (Complex.I • (metric a b h g).lineTheta (display a (admitted b h i))) =
    evaluate (PoincareDescent.dz b i).domain z
        (Complex.I • g.lineTheta (PoincareDescent.dz b i)) := by
  rw [theta a b h g i]
  rfl

theorem positive (hg : g.IsPositive) : (metric a b h g).IsPositive := by
  apply Metric.positive_of_cover
  intro x
  refine ⟨display a (admitted b h x),(base_iff a (admitted b h x)).mpr (b.mem x),?_⟩
  rw [Metric.iCurvature,curvature_eq a b h g x]
  exact hg (PoincareDescent.dz b x) x ((PoincareDescent.dz_base b x _).mpr (b.mem x))

end ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates
