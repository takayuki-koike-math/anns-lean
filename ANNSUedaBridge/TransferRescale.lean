module

public import ANNSUedaBridge.TransferFamily

/-! # ANNS III.3.12. The rescaled pencil through the quadratic polynomial. -/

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
namespace Transfer
variable {r s R K δ : ℝ} {a b c z w μ : ℂ} {f g ρ : ℂ → ℂ} {m n : ℕ}


/-- The blow-up in the coefficient of z². At a = 0 this is the
quadratic map with the same multiplier. -/
def pencil (f : ℂ → ℂ) (p : ℂ × ℂ) := p.2 * dslope f 0 (p.1*p.2) + p.2^2
theorem pencil_zero (f : ℂ → ℂ) (z : ℂ) :
    pencil f (0,z) = deriv f 0 * z + z^2 := by
  simp [pencil,mul_comm]
theorem pencil_scale (hz : f 0 = 0) (a z : ℂ) :
    a * pencil f (a,z) = f (a*z) + a*z^2 := by
  simp only [pencil,mul_add,← mul_assoc,Jet.slope,hz,sub_zero]
theorem pencil_analytic (hf : AnalyticAt ℂ f (a*z)) :
    AnalyticAt ℂ (pencil f) (a,z) :=
  (analyticAt_snd.mul ((hf.dslope 0).comp (f := fun p : ℂ × ℂ => p.1*p.2) (x := (a,z))
    (analyticAt_fst.mul analyticAt_snd))).add
    (analyticAt_snd.pow _)

theorem pencil_deriv (hz : f 0 = 0) (hf : AnalyticAt ℂ f (a*z)) :
    deriv (fun w => pencil f (a,w)) z = deriv f (a*z) + 2*z := by
  have hp := ((hasDerivAt_id' z).pow 2)
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul,pencil_zero]
    simpa using! (((hasDerivAt_id' z).const_mul (deriv f 0)).add hp).deriv
  have hd : DifferentiableAt ℂ (fun w => pencil f (a,w)) z :=
    ((pencil_analytic hf).comp₂ (f := fun _ : ℂ => a) (g := id) (x := z)
      analyticAt_const analyticAt_id).differentiableAt
  have h := (hd.hasDerivAt.const_mul a).unique
    (((hf.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul a)).add
      (hp.const_mul a)).congr_of_eventuallyEq (Eventually.of_forall (pencil_scale hz a)))
  apply mul_left_cancel₀ ha
  exact h.trans (by push_cast; ring)

end Transfer
end
end ANNS.ChapterIII.Dynamics
