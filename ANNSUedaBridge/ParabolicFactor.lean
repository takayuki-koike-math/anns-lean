module

public import ANNSUedaBridge.ParabolicOrder

/-! # ANNS III.3.16. Analyticity, tangency and the nonzero leading coefficient. -/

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

variable {F G f g u v b : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Parabolic
variable (p : Parabolic F k a)
include p

theorem factor : ∃ b, AnalyticAt ℂ b 0 ∧ b 0 = a ∧
    ∀ᶠ w in 𝓝 (0:ℂ), F w = w * (1 + w^k * b w) := by
  obtain ⟨b,hb,t⟩ := p.contact
  refine ⟨b,hb.1,t,?_⟩
  filter_upwards [hb.2] with w hw
  rw [id_eq,pow_succ] at hw
  linear_combination hw

theorem zero : F 0 = 0 := by
  obtain ⟨_,_,_,e⟩ := p.factor
  exact e.self_of_nhds.trans (zero_mul _)

theorem analytic : AnalyticAt ℂ F 0 := by
  obtain ⟨b,hb,_,t⟩ := p.factor
  have e : F =ᶠ[𝓝 (0:ℂ)] (fun w => w * (1 + w^k * b w)) := t
  exact (analyticAt_id.mul (analyticAt_const.add ((analyticAt_id.pow k).mul hb))).congr e.symm

theorem first : deriv F 0 = 1 := by
  obtain ⟨b,hb,_,t⟩ := p.factor
  have u : AnalyticAt ℂ (fun w => 1 + w^k * b w) 0 :=
    analyticAt_const.add ((analyticAt_id.pow k).mul hb)
  have d := ((hasDerivAt_id' (0:ℂ)).mul u.differentiableAt.hasDerivAt).congr_of_eventuallyEq t
  simpa [zero_pow p.positive.ne'] using d.deriv

theorem nonidentity : ¬ F =ᶠ[𝓝 (0:ℂ)] id := by
  obtain ⟨b,hb,t⟩ := p.contact
  intro hi
  have u := Jet.leading p.analytic analyticAt_id hb
  rw [hi.iteratedDeriv_eq,t,sub_self] at u
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) p.ne) u.symm

end Parabolic
end
end ANNS.ChapterIII.Dynamics
