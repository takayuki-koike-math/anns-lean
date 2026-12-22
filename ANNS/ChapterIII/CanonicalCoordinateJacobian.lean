module

public import ANNS.ChapterIII.PoincarePositiveCanonical
public import ANNS.ChapterIII.ExteriorReadChange

/-! # ANNS v1.2 p.516. Jacobian factors in arbitrary admitted coordinates on a curve -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

variable {X : Type} [TopologicalSpace X] {A B : Atlas X}
    {c d e : OpenPartialHomeomorph X (H 1)} {x : X}


def jac (c d : OpenPartialHomeomorph X (H 1)) (x : X) : ℂ :=
  (Jacobian.hol (d ∘ c.symm) (c x)).det

variable (hc : A.Admits ⟨1,c⟩) (hd : A.Admits ⟨1,d⟩) (he : A.Admits ⟨1,e⟩)
    (hx : x ∈ c.source) (hy : x ∈ d.source) (hz : x ∈ e.source)

include hc hd he hx hy hz in
theorem jac_comp : jac c e x = jac d e x * jac c d x := by
  unfold jac
  have h := Tangent.jacobian_cocycle hc hd he hx hy hz
  exact (congrArg Matrix.det h).trans (Matrix.det_mul _ _)

include hx in
theorem jac_self : jac c c x = 1 := by
  have h : c ∘ c.symm =ᶠ[𝓝 (c x)] id := c.eventually_right_inverse (c.map_source hx)
  unfold jac
  have heq : Jacobian.hol (c ∘ c.symm) (c x) = Jacobian.hol id (c x) :=
    congrArg (fun t : H 1 →L[ℂ] H 1 ↦ LinearMap.toMatrix' t.toLinearMap)
      (h.fderiv_eq (𝕜:=ℂ))
  rw [heq,Jacobian.hol_id,Matrix.det_one]

include hc hd hx hy in
theorem jac_ne : jac c d x ≠ 0 := by
  have h := jac_comp hc hd hc hx hy hx
  rw [jac_self hx] at h
  exact right_ne_zero_of_mul_eq_one h.symm

include hc hd hx hy in
theorem jac_good : A.Good (jac c d) x := by
  have h : AnalyticAt ℂ (d ∘ c.symm) (c x) := (hc.transition hd hx hy).2
  have hf : A.Good (fun t ↦ fderiv ℂ (d ∘ c.symm) (c t)) x :=
    (good_chart hc hx).postcomp h.fderiv
  have ht := (good_pi.mp (hf.clm_apply (good_const (OneOne.e 0)))) 0
  refine ht.congr (Eventually.of_forall fun t ↦ ?_)
  rw [jac,Matrix.det_fin_one,Jacobian.hol_apply]

theorem native_change (a : A.Pure 1) {i j : X} (hi : x ∈ (a.coord i).source)
    (hj : x ∈ (a.coord j).source) :
    (PoincareDescent.dz a i).coefficient (PoincareDescent.dz a j) 0 0 x =
    jac (a.coord i) (a.coord j) x :=
  (Metric.native_coeff (L:=(canonical a).data) i j hi hj).trans
    (canonical_transition a i j hi hj)

end ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates
