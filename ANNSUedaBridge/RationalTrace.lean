module

public import ANNSUedaBridge.RationalOrder

/-! # ANNS III.3.11. Analyticity of both normalized degree-one lifts. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SingularAngle
open CircleDeg1Lift
variable {t θ : ℝ} {n q : ℕ} {g : Circle → Circle}
variable {k : Circle ≃ₜ Circle} {μ : Circle}

theorem analytic_of_units {F : CircleDeg1Liftˣ}
    (ha : AnalyticOnNhd ℝ (F : CircleDeg1Lift) univ)
    (hb : AnalyticOnNhd ℝ (↑F⁻¹ : CircleDeg1Lift) univ) :
    Collar.RealAnalytic (unitCircleHomeomorph F) (unitCircleHomeomorph_positive F) := by
  refine ⟨fun x => canonical_analytic F ha x (mem_univ _),?_⟩
  let U := unitOrientationLift (unitCircleHomeomorph_positive F)
  have e : unitCircleMap U = unitCircleMap F :=
    unitOrientationLift_projects (unitCircleHomeomorph_positive F)
  have w : unitCircleMap (↑U⁻¹) = unitCircleMap (↑F⁻¹) := by
    funext z
    apply (unitCircleHomeomorph F).injective
    change unitCircleMap F _ = unitCircleMap F _
    rw [unitCircleMap_inv_apply,← e,unitCircleMap_inv_apply]
  obtain ⟨m,hm⟩ := (circleMap_eq_iff_integer_shift
    (toOrderIso U⁻¹).continuous (toOrderIso F⁻¹).continuous).mp
    (unitCircleMap_injective_on_circleMaps w)
  change ∀ x, AnalyticAt ℝ (↑U⁻¹ : CircleDeg1Lift) x
  rw [show ⇑(↑U⁻¹ : CircleDeg1Lift) = fun x => (↑F⁻¹:CircleDeg1Lift) x + m from funext hm]
  exact fun x => (hb x (mem_univ _)).add analyticAt_const

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
