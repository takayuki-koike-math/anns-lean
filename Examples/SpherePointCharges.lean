module

import ANNS.ChapterI.SpherePointMasses

/-! Exercise I.5: original LF currents, integer charges, and an actual integral primitive. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open ANNS Bundle TopologicalSpace
open scoped BigOperators

open SpherePointCurrents

variable (A : SmoothBundle.AdaptedCenters (E := Model) (Fin 1 → ℂ) (Trivial Sphere (Fin 1 → ℂ)))
    (K : CompactExhaustion Sphere) {N : ℕ} (p : Fin N → Sphere) (n : Fin N → ℤ)

example :
    (∃ T : ManifoldCurrents.Current A K 1,
      ManifoldExteriorDerivative.currentD (p := 0) A K 1 T=
        massSum A K p (fun j ↦ (n j : ℂ))) ↔ (∑ j,n j)=0 :=
  integer_exists_primitive_iff A K p n

example (base : Sphere) (h : (∑ j,n j)=0) :
    ManifoldExteriorDerivative.currentD (p := 0) A K 1
      (primitive A K base p (fun j ↦ (n j : ℂ)))=
        massSum A K p (fun j ↦ (n j : ℂ)) :=
  integer_primitive_solution A K base p n h

example (x : Sphere) (φ : ManifoldCompactDeRham.Space A K 0) :
    pointMass A K x φ=ManifoldZeroCohomology.value A φ.val x :=
  pointMass_apply A K x φ

example (x : Ambient) :
    x ∈ Metric.sphere (0 : Ambient) 1 ↔ (x 0)^2+(x 1)^2+(x 2)^2=1 :=
  sphere_equation x
