module

public import ANNSUedaBridge.WeldingObstruction

/-! # ANNS III.3.11. Positive traces and rotations. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

theorem Positive.comp (p : Positive f) (q : Positive g) (h : MapsTo g rim rim) :
    Positive (f ∘ g) := by
  intro x hx
  obtain ⟨r,d,t,v,w⟩ := p (g x) (h hx)
  obtain ⟨s,e,b,a,c⟩ := q x hx
  refine ⟨s*r,d*e,mul_pos b t,v.comp x a h,?_⟩
  rw [comp_apply,Complex.ofReal_mul,mul_comm d,mul_assoc (s:ℂ),← w,← mul_assoc,c,mul_assoc]

theorem Positive.continuousOn (p : Positive f) : ContinuousOn f rim := by
  intro x hx
  obtain ⟨_,_,_,u,_⟩ := p x hx
  exact u.continuousWithinAt

def rotBy (μ z : ℂ) := μ*z

theorem rotation_maps (h : μ ∈ rim) : MapsTo (rotBy μ) rim rim := by
  intro z hz
  simp [rotBy, rim] at *
  rw [h,hz,one_mul]

theorem rotation_positive (μ : ℂ) : Positive (rotBy μ) := by
  intro x hx
  exact ⟨1,μ,one_pos,(by unfold rotBy; simpa only [mul_one] using
    ((hasDerivAt_id' x).const_mul μ).hasDerivWithinAt (s := rim)),
    by simp [rotBy,mul_comm]⟩

theorem rotation_analytic (μ : ℂ) : TraceAnalytic (rotBy μ) :=
  ⟨rotBy μ,fun _ _ => analyticAt_const.mul analyticAt_id,fun _ _ => rfl⟩

theorem rotBy_inv (h : μ ∈ rim) : μ⁻¹ ∈ rim :=
  show ‖μ⁻¹‖ = 1 by rw [norm_inv,show ‖μ‖ = 1 from h,inv_one]

end Welding
end
end ANNS.ChapterIII.Dynamics
