module

public import ANNSUeda.Suspension.Transverse

/-! # ANNS IV.7. Leading coefficients of analytic differences, in actual iterated derivatives. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

namespace Jet
variable {F G H f : ℂ → ℂ} {n : ℕ}

/-- A local analytic multiple, including its leading coefficient. -/
def Contact (F G : ℂ → ℂ) (n : ℕ) (H : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ H 0 ∧ ∀ᶠ w in 𝓝 (0:ℂ), F w - G w = w^n * H w

theorem differentiate (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0)
    (h : Contact F G (n+1) H) :
    Contact (deriv F) (deriv G) n (fun w => ((n:ℂ)+1) * H w + w * deriv H w) := by
  refine ⟨(analyticAt_const.mul h.1).add (analyticAt_id.mul h.1.deriv),?_⟩
  have he : (fun w => F w - G w) =ᶠ[𝓝 (0:ℂ)] (fun w => w^(n+1) * H w) := h.2
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,
    h.1.eventually_analyticAt,he.deriv] with w h1 h2 h3 hd
  have hv := (h1.differentiableAt.hasDerivAt.sub h2.differentiableAt.hasDerivAt).deriv.symm.trans
    (hd.trans (((hasDerivAt_id' w).pow (n+1)).mul h3.differentiableAt.hasDerivAt).deriv)
  simp only [hv,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.pow_apply,pow_succ]
  ring

theorem leading (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0) (h : Contact F G n H) :
    iteratedDeriv n F 0 - iteratedDeriv n G 0 = (n.factorial:ℂ) * H 0 := by
  induction n generalizing F G H with
  | zero => simpa using h.2.self_of_nhds
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',ih hf.deriv hg.deriv (differentiate hf hg h),
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem slope (f : ℂ → ℂ) (w : ℂ) : w * dslope f 0 w = f w - f 0 := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 w

end Jet

end
end ANNS.ChapterIV.Suspension
