module

public import ANNSUedaBridge.HardyLinearization

/-! # ANNS III.3.13. A local inverse gaining three derivatives. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

theorem invertible : HasStrictFDerivAt schwarz
    (ContinuousLinearEquiv.refl ℂ H : H →L[ℂ] H) 0 := strict_schwarz

def reverseS : H → H :=
  HasStrictFDerivAt.localInverse schwarz (ContinuousLinearEquiv.refl ℂ H) 0 invertible

@[simp] theorem reverse_zero : reverseS 0 = 0 := by
  simpa only [schwarz_zero,reverseS] using invertible.localInverse_apply_image

theorem strict_reverse : HasStrictFDerivAt reverseS (ContinuousLinearMap.id ℂ H) 0 := by
  have h := invertible.to_localInverse
  rw [schwarz_zero] at h
  exact h

theorem reverse_eq : ∀ᶠ a : H in 𝓝 0, S (chart (reverseS a)) =ᶠ[𝓝 0] realize 1 a := by
  have t : Tendsto reverseS (𝓝 0) (𝓝 0) := by
    simpa only [reverse_zero] using strict_reverse.continuousAt.tendsto
  have e : ∀ᶠ a : H in 𝓝 0, schwarz (reverseS a) = a := by
    simpa only [schwarz_zero,reverseS] using invertible.eventually_right_inverse
  filter_upwards [t.eventually schwarz_eq,e] with a h y
  rw [y] at h
  exact h.symm

/-- Local inverse of the Schwarzian with all three jet conditions,
mapping order 1 to order 4. -/
def solveS (a : H) : H := center (reverseS a)

theorem solveS_jet (a : H) : Schwarzian.Jet (realize 4 (solveS a)) 1 := chart_jet _

theorem solveS_eq :
    ∀ᶠ a : H in 𝓝 0, S (realize 4 (solveS a)) =ᶠ[𝓝 0] realize 1 a := reverse_eq

theorem solveS_unique : ∀ᶠ a : H in 𝓝 0, ∀ h : ℂ → ℂ,
    Schwarzian.Jet h 1 → S h =ᶠ[𝓝 0] realize 1 a → h =ᶠ[𝓝 0] realize 4 (solveS a) := by
  filter_upwards [solveS_eq] with a ha
  exact fun h hh e => hh.ext (solveS_jet a) one_ne_zero (e.trans ha.symm)

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
