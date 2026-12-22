module

public import ANNSUedaBridge.CylinderPeriodization
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # ANNS III.3.12. Horizontal cutoff profiles. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open scoped ContDiff


/-- Size bounds on the first three horizontal jets of the cutoff.
No uniform estimates on vertical derivatives are needed. -/
structure Profile (M : ℝ) (f : ℝ → ℂ) : Prop where
  pos : 0 < M
  smooth : ContDiff ℝ ∞ f
  off : ∀ x, 1/2 ≤ |x| → f =ᶠ[𝓝 x] 0
  value : ∀ x, ‖f x‖ ≤ M
  first : ∀ x, ‖deriv f x‖ ≤ M
  second : ∀ x, ‖deriv (deriv f) x‖ ≤ M

theorem profile_bound (hc : Continuous f) (ho : ∀ x, 1/2 ≤ |x| → f =ᶠ[𝓝 x] 0) :
    ∃ M, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨B,h⟩ := (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 B,fun x => ?_⟩
  by_cases hx : 1/2 ≤ |x|
  · rw [(ho x hx).eq_of_nhds]
    simpa only [Pi.zero_apply,norm_zero] using le_max_left (0:ℝ) B
  exact (h x (abs_le.mp (le_of_not_ge hx))).trans (le_max_right _ _)

theorem profile_deriv (ho : ∀ x, 1/2 ≤ |x| → f =ᶠ[𝓝 x] 0) :
    ∀ x, 1/2 ≤ |x| → deriv f =ᶠ[𝓝 x] 0 := by
  intro x hx
  simpa using (ho x hx).deriv

theorem exists_profile (hf : ContDiff ℝ ∞ f) (ho : ∀ x, 1/2 ≤ |x| → f =ᶠ[𝓝 x] 0) :
    ∃ M, Profile M f := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨B,hb⟩ := profile_bound hf.continuous ho
  obtain ⟨C,hc⟩ := profile_bound hd.continuous (profile_deriv ho)
  obtain ⟨D,hD⟩ := profile_bound he.continuous (profile_deriv (profile_deriv ho))
  refine ⟨max 1 (max B (max C D)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hf,ho,fun x => (hb x).trans ?_,fun x => (hc x).trans ?_,fun x => (hD x).trans ?_⟩
  all_goals simp

end Renormalization
end
end ANNS.ChapterIII.Dynamics
