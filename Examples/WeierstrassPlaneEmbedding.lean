import ANNS.ChapterIII.WeierstrassPlaneEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
open Filter Set ANNS.Projective ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.WeierstrassPlane ComplexGeometry.ProjectiveAtlas ComplexTangent
open scoped Topology PeriodPair LinearAlgebra.Projectivization
noncomputable section
variable (L : PeriodPair) (x y z a b : ℂ)

example : HasDerivAt (fun w : ℂ ↦ w * X₀ L w / Y₀ L w) (-(1/2)) 0 :=
  local_coordinate L

example (hz : z ∉ L.lattice) : deriv ℘'[L] z = 6 * (℘[L] z * ℘[L] z) - L.g₂ / 2 :=
  second L hz

example (hz : z ∉ L.lattice) (h : ℘'[L] z = 0) : deriv ℘'[L] z ≠ 0 :=
  (affine_immersion L hz).resolve_left (not_ne_iff.mpr h)

example (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) (he : ℘[L] x = ℘[L] y)
    (hd : ℘'[L] x = ℘'[L] y) : y - x ∈ L.lattice :=
  separate L hx hy he hd

example : ∃ t : ℂ, t ∉ L.lattice ∧ ℘[L] t = a := takes_value L a

example (h : b ^ 2 = 4 * a ^ 3 - L.g₂ * a - L.g₃) :
    ∃ t : ℂ, t ∉ L.lattice ∧ ℘[L] t = a ∧ ℘'[L] t = b :=
  (on_cubic L a b).mpr h

example : plane L x = plane L y ↔ y - x ∈ L.lattice := plane_eq_iff L

example : parametrization L 0 = Projectivization.mk ℂ ![0,0,1]
    (by intro h; simpa using congrFun h 2) := param_origin L

example (hz : z ∉ L.lattice) : parametrization L (project L z) =
    Projectivization.mk ℂ ![1,℘[L] z,℘'[L] z] (by intro h; simpa using congrFun h 0) :=
  param_affine L hz

example : AnalyticAt ℂ (liftAt L 0) 0 := liftAt_analytic L (Or.inl rfl)

example : ∀ᶠ w in 𝓝 (0:ℂ), liftAt L 0 w ∈ (plane L w).submodule :=
  liftAt_line L (Or.inl rfl)

example : (torusAtlas L).Regular (standard 2) (parametrization L) :=
  param_regular L

example : HasDerivAt (ratio L 2 1) (-(1/2)) 0 := ratio_at_origin L

example : (torusAtlas L).Immersion (standard 2) (parametrization L) :=
  param_immersion L

example (p : P2) : (∃ q, parametrization L q = p) ↔
    p.rep 2 ^ 2 * p.rep 0 - 4 * p.rep 1 ^ 3 + L.g₂ * p.rep 1 * p.rep 0 ^ 2 +
      L.g₃ * p.rep 0 ^ 3 = 0 := by
  change p ∈ range (parametrization L) ↔ p ∈ cubic L
  rw [param_image]

example (τ : ℂ) (hτ : 0 < τ.im) :
    let Λ := WeierstrassPlane.normalized τ hτ
    (torusAtlas Λ).ProperEmbedding (standard 2) (parametrization Λ) ∧
      range (parametrization Λ) = cubic Λ :=
  cubic_embedding (WeierstrassPlane.normalized τ hτ)

end

#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.punctured
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.X₀
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.Y₀
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.X₀_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.Y₀_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.X₀_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.Y₀_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.X₀_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.Y₀_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.Y₀_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.derivative_near_origin
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.local_coordinate
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.vanish_at_origin
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.pole_obstruction
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.isolated_derivative
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.first
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.second_aux
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.second
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.separate
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.affine_immersion
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.inverseOffset
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.offset_periodic
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.offset_regular_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.offset_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.takes_value
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.on_cubic
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.P2
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.coordinates
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.coordinates_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.plane
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.equation
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.cubic
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.homogeneous
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.cubic_mk
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.plane_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.periodic
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.plane_eq_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.plane_image
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.Torus
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.project
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.project_surjective
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.same_class
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parametrization
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parametrization_project
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.param_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.param_image
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.param_origin
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.param_affine
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.normalized
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.representative
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.liftAt
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.liftAt_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.liftAt_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.liftAt_line
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.torusAtlas
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.window
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.center
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.window_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.window_project
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.window_left
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parameter
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parameter_self
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parameter_good
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parameter_project
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parameter_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.param_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.ratio
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.ratio_at_origin
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.ratio_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.unramified
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.ratio_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.param_immersion
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.param_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.cubic_embedding
