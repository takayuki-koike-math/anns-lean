module

public import ANNSUedaBridge.LinearGermScale

/-! # ANNS III.3.10. Eliminating an arbitrary first derivative in (251). -/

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
namespace Schroeder
open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension Asymptotics
variable {μ b c z : ℂ} {θ : ℝ} {f g h k : ℂ → ℂ} {n : ℕ}
theorem WithDerivative.normalize (u : WithDerivative f μ b h) :
    Linearizing f μ (fun z => h (z/b)) := by
  have e := u.scale (inv_ne_zero u.regular)
  rw [mul_inv_cancel₀ u.regular,withDerivative_one] at e
  simpa only [div_eq_mul_inv,mul_comm b⁻¹] using e

theorem prescribed_iff (s : b ≠ 0) :
    (∃ h, WithDerivative f μ b h) ↔ ∃ h, Linearizing f μ h := by
  constructor
  · rintro ⟨h,v⟩
    exact ⟨_,v.normalize⟩
  rintro ⟨h,v⟩
  have t := (withDerivative_one.mpr v).scale s
  rw [one_mul] at t
  exact ⟨_,t⟩

theorem WithDerivative.asGerm (u : WithDerivative f μ b h) :
    ∃ H : Germ, (H.e : ℂ → ℂ) = h ∧ H.multiplier = b := by
  obtain ⟨H,rfl⟩ := Germ.represents u.analytic u.zero (u.first.trans_ne u.regular)
  exact ⟨H,rfl,u.first⟩
end Schroeder
end
end ANNS.ChapterIII.Dynamics
