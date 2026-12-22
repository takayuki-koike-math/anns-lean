module

public import ANNSUeda.Suspension.ContactSubstitution

/-! # ANNS IV.7. Holomorphic dependence of all transverse jets on the base parameter. -/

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

def vertical (f : ℂ × ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :=
  iteratedDeriv n (fun t => f (p.1,t)) p.2

theorem vertical_succ {f : ℂ × ℂ → ℂ} {n : ℕ} {p : ℂ × ℂ}
    (h : ContDiffAt ℂ 1 (vertical f n) p) :
    vertical f (n+1) p = fderiv ℂ (vertical f n) p (0,1) := by
  unfold vertical
  rw [iteratedDeriv_succ]
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

theorem vertical_smooth {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (h : ContDiffAt ℂ ∞ f p) (n : ℕ) : ContDiffAt ℂ ∞ (vertical f n) p := by
  induction n with
  | zero =>
    have he : vertical f 0 = f := by ext x; simp [vertical]
    rw [he]
    exact h
  | succ n ih =>
    have hd : ContDiffAt ℂ ∞ (fderiv ℂ (vertical f n)) p := ih.fderiv_right (by simp)
    have hk : ContDiffAt ℂ 1 (vertical f n) p := ih.of_le (by simp)
    apply (hd.clm_apply (contDiffAt_const (c := ((0,1):ℂ × ℂ)))).congr_of_eventuallyEq
    filter_upwards [hk.eventually (by simp)] with x hx using vertical_succ hx

theorem analytic {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℂ ∞ f z) : AnalyticAt ℂ f z := by
  have hc : ContDiffAt ℂ 1 f z := h.of_le (by simp)
  exact DifferentiableOn.analyticAt (s := {w | ContDiffAt ℂ 1 f w})
    (fun _ hw => (show ContDiffAt ℂ 1 f _ from hw).differentiableAt (by simp)
      |>.differentiableWithinAt)
    (hc.eventually (by simp))

end Jet

end
end ANNS.ChapterIV.Suspension
