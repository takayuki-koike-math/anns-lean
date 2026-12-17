module

public import ANNS.ChapterIII.ReciprocalCharts

/-! # ANNS III.2.23. The overlap derivative and the sign of the tangent transition -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

theorem recip_derivative {z : H 1} (hz : z 0 ≠ 0) :
    fderiv ℂ recip z (Pi.single 0 1) 0 = -((z 0) ^ 2)⁻¹ := by
  have hd := (hasDerivAt_inv hz).hasFDerivAt.comp z (coord_deriv 0 z)
  have hr : DifferentiableAt ℂ recip z := differentiableAt_pi.mpr fun _ ↦ hd.differentiableAt
  have e := (fderiv_apply hr 0).symm.trans hd.fderiv
  refine (congrArg (fun f : H 1 →L[ℂ] ℂ ↦ f (Pi.single 0 1)) e).trans ?_
  simp

theorem axis_velocity {i j : Fin 2} (hne : i ≠ j) {x : Space 1}
    (hi : x ∈ (patch i).source) (hj : x ∈ (patch j).source) :
    (pureStd 1).velocity (axis j) (axis i) x (Pi.single 0 1) 0 = -(patch i x 0)^2 := by
  rw [Pure.velocity,axis_chart,axis_chart]
  change fderiv ℂ (patch i ∘ (patch j).symm) (patch j x) (Pi.single 0 1) 0 = _
  rw [reciprocal _ _ hne.symm,recip_derivative (overlap_ne hne.symm hj hi),← inv_pow,
    ← overlap_coord hne.symm hj]

theorem tangent_change {i j : Fin 2} (hne : i ≠ j) {x : Space 1}
    (hi : x ∈ (patch i).source) (hj : x ∈ (patch j).source) :
    (Tangent.curveDisplay (pureStd 1) (axis i)).coefficient
      (Tangent.curveDisplay (pureStd 1) (axis j)) 0 0 x = -(patch i x 0)^2 := by
  have hi' : x ∈ ((pureStd 1).coord (axis i)).source := by rw [axis_chart]; exact hi
  have hj' : x ∈ ((pureStd 1).coord (axis j)).source := by rw [axis_chart]; exact hj
  exact (Tangent.curve_coeff _ hj' hi').trans (axis_velocity hne hi hj)

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
