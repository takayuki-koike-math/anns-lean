module

public import ANNS.ChapterIII.MetricInvariants

/-! # ANNS III.1, p.374. Actual exterior derivative of a pulled back (1,1)-form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

open Hypersurface Jacobian

variable {F G : H n → H n} {U V : Set (H n)}

theorem exterior_pull (ha : Smooth a (F x)) (hf : AnalyticAt ℂ F x) :
    extDeriv (form (pullMetric a F)) x =
      (extDeriv (form a) (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  have he : form (pullMetric a F) =ᶠ[𝓝 x]
      (fun z ↦ (form a (F z)).compContinuousLinearMap (fderiv ℝ F z)) :=
    hf.eventually_analyticAt.mono fun _ hy ↦ form_pull a hy.differentiableAt
  rw [he.extDeriv_eq]
  exact extDeriv_pullback (form_deriv ha) ((hf.contDiffAt (n := 2)).restrict_scalars ℝ) (by simp)

theorem closed_pull_iff (ha : Smooth a (F x)) (h : Biholomorphic F G U V) (hx : x ∈ U) :
    extDeriv (form (pullMetric a F)) x = 0 ↔ extDeriv (form a) (F x) = 0 := by
  rw [exterior_pull ha (h.forward x hx)]
  have he (w : H n) : fderiv ℝ F x (fderiv ℂ G (F x) w) = w := by
    rw [((h.forward x hx).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact h.right_deriv hx w
  constructor
  · intro hz
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : extDeriv (form a) (F x) (fderiv ℝ F x ∘ (fderiv ℂ G (F x) ∘ v)) = 0 :=
      DFunLike.congr_fun hz _
    rw [show fderiv ℝ F x ∘ (fderiv ℂ G (F x) ∘ v) = v from funext (fun i ↦ he (v i))] at hv
    exact hv
  · intro hz
    rw [hz]
    rfl

end ANNS.ChapterIII.NormalCoordinates
