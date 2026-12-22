module

public import ANNSUedaBridge.HardySchwarzian

/-! # ANNS III.3.13. Linearization of the Schwarzian on the space of normalized functions. -/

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

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x₀ : E} {u v : E → H} {L M : E →L[ℂ] H}

theorem replaceStrict (p : HasStrictFDerivAt u L x₀) (e : L = M) : HasStrictFDerivAt u M x₀ := e ▸ p

theorem strict_mul (hs : 0 < s) (p : HasStrictFDerivAt u L x₀)
    (q : HasStrictFDerivAt v M x₀) :
    HasStrictFDerivAt (fun x => mul hs (u x) (v x))
      ((mul hs (u x₀)).comp M + ((mul hs).comp L).flip (v x₀)) x₀ :=
  (((mul hs).hasStrictFDerivAt).comp x₀ p).clm_apply q

theorem strict_mul_zero (hs : 0 < s) (p : HasStrictFDerivAt u (0 : E →L[ℂ] H) x₀)
    (q : HasStrictFDerivAt v M x₀) (h : u x₀ = 0) :
    HasStrictFDerivAt (fun x => mul hs (u x) (v x)) (0 : E →L[ℂ] H) x₀ := by
  have t := strict_mul hs p q
  refine replaceStrict t ?_
  apply ContinuousLinearMap.ext
  intro a
  simp [h]

end

theorem strict_pre : HasStrictFDerivAt pre curvature 0 := by
  have t := strict_mul (show 0 < 1 by decide) (curvature.hasStrictFDerivAt (x:=0))
    invSlope_analytic.hasStrictFDerivAt
  refine replaceStrict t ?_
  apply ContinuousLinearMap.ext
  intro a
  simp [mul_unit]

theorem strict_schwarz : HasStrictFDerivAt schwarz (ContinuousLinearMap.id ℂ H) 0 := by
  have e := strict_mul (show 0 < 1 by decide) (hasStrictFDerivAt_id (𝕜:=ℂ) (0:H))
    invSlope_analytic.hasStrictFDerivAt
  have t := strict_mul (show 0 < 1 by decide) strict_pre strict_pre
  refine replaceStrict (e.sub (t.const_smul (3/2:ℂ))) ?_
  apply ContinuousLinearMap.ext
  intro a
  simp [mul_unit]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
