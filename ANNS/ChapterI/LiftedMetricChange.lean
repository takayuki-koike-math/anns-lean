module

public import ANNS.ChapterI.MetricCoordinateChange

/-! # I.8.3–6. Equivariance of the spray under the derivative of the lifted coordinate change -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


def liftMap (e : E → E) (z : E × E) : E × E := (e z.1,fderiv ℝ e z.1 z.2)

variable {e : E → E} {z : E × E}

theorem lift_smooth (he : ContDiffAt ℝ ∞ e z.1) : ContDiffAt ℝ ∞ (liftMap e) z :=
  (he.comp z contDiffAt_fst).prodMk
    (((he.fderiv_right (m:=∞) (by simp)).comp z contDiffAt_fst).clm_apply contDiffAt_snd)

theorem lift_deriv (he : ContDiffAt ℝ ∞ e z.1) (u : E × E) :
    fderiv ℝ (liftMap e) z u=(fderiv ℝ e z.1 u.1,
      fderiv ℝ (fderiv ℝ e) z.1 u.1 z.2 + fderiv ℝ e z.1 u.2) := by
  let c (t : ℝ) := z + t • u
  have hc : HasDerivAt c u 0 := MetricData.line_deriv z u
  have h0 : c 0=z := by simp [c]
  have hd := ((lift_smooth he).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (liftMap e) (fderiv ℝ (liftMap e) z) (c 0) := by rwa [h0]
  apply (hd'.comp_hasDerivAt 0 hc).unique
  have hp := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hc
  have hv := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hc
  change HasDerivAt (fun t ↦ (c t).1) u.1 0 at hp
  change HasDerivAt (fun t ↦ (c t).2) u.2 0 at hv
  have hs : ContDiffAt ℝ ∞ e (c 0).1 := by rwa [h0]
  have h₁ := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp
  have h₂ := (((hs.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp).clm_apply hv
  simp only [comp_apply,h0] at h₁ h₂
  exact h₁.prodMk h₂

theorem MetricData.IsChange.lift [FiniteDimensional ℝ E] {m n : MetricData E}
    (H : MetricData.IsChange m n e z.1) :
    fderiv ℝ (liftMap e) z (m.spray.field z)=n.spray.field (liftMap e z) := by
  rw [lift_deriv H.smooth]
  exact Prod.ext rfl (H.acceleration z.2)

end ANNS.NormalGeometry
