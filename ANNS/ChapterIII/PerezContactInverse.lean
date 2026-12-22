module

public import ANNS.ChapterIII.CircleExteriorTrace

/-! # ANNS III.3.24. Analytic control of the inverse circle coordinate. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

open Collar

theorem inverse_extension {η : Circle ≃ₜ Circle} {p : PreservesUnitOrientation η}
    (a : RealAnalytic η p) (v : Extends η H) :
    ∃ (J : ℂ → ℂ) (q : PreservesUnitOrientation η.symm),
      Extends η.symm J ∧ RealAnalytic η.symm q := by
  let T : ℝ ≃o ℝ := CircleDeg1Lift.toOrderIso (unitOrientationLift p)⁻¹
  have hi (t : ℝ) :
      Circle.exp (2 * Real.pi * (↑(unitOrientationLift p)⁻¹ : CircleDeg1Lift) t) =
      η.symm (Circle.exp (2 * Real.pi * t)) := by
    apply η.injective
    rw [η.apply_symm_apply,← unitOrientationLift_projection p]
    change Circle.exp (2 * Real.pi * (↑(unitOrientationLift p) * ↑(unitOrientationLift p)⁻¹ :
      CircleDeg1Lift) t) = _
    simp
  obtain ⟨J,d⟩ := extend a.2 hi
  have q : PreservesUnitOrientation η.symm :=
    increasing_orientation T.continuous T.strictMono hi
  exact ⟨J,q,d,analytic_of_extensions d v q⟩

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
