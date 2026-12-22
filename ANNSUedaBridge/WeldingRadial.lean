module

public import ANNSUedaBridge.WeldingOuter

/-! # ANNS III.3.11. A quantitative normal estimate from a positive angular derivative. -/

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

def project (z : ℂ) := z / (‖z‖:ℂ)

theorem project_unit (hz : z ≠ 0) : project z ∈ rim := by
  change ‖project z‖ = 1
  rw [project,norm_div,Complex.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

theorem project_at (hz : z ∈ rim) : project z = z := by
  simp only [project,show ‖z‖ = 1 from hz,Complex.ofReal_one,div_one]

theorem project_limit (hx : x ∈ rim) : Tendsto project (𝓝 x) (𝓝 x) := by
  have e : ContinuousAt project x :=
    continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (unit_ne hx)))
  simpa only [project_at hx] using e.tendsto

theorem split_radial (hz : z ≠ 0) :
    z - project z = (↑(‖z‖ - 1):ℂ) * project z := by
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,project,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

theorem radial_estimate {t : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hy : y ∈ rim)
    (hfy : f y ∈ rim) (e : z-y = (t:ℂ)*y)
    (h : ‖f z-f y-(z-y)*d‖ ≤ r/2 * ‖z-y‖)
    (u : ‖y*d-(r:ℂ)*f y‖ ≤ r/2) : 1 ≤ ‖f z‖ := by
  have hn : ‖z-y‖ = t := by rw [e,norm_mul,Complex.norm_of_nonneg ht,(show ‖y‖ = 1 from hy),mul_one]
  rw [hn] at h
  have p : ‖f z - (↑(1+t*r):ℂ)*f y‖ ≤ t*r := by
    have a : f z - (↑(1+t*r):ℂ)*f y =
        (f z-f y-(z-y)*d) + (t:ℂ)*(y*d-(r:ℂ)*f y) := by
      rw [e]
      push_cast
      ring
    rw [a]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_of_nonneg ht]
    linarith [mul_le_mul_of_nonneg_left u ht]
  have l := norm_sub_norm_le ((↑(1+t*r):ℂ)*f y) (f z)
  rw [norm_sub_rev,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ 1+t*r),
    (show ‖f y‖ = 1 from hfy),mul_one] at l
  linarith

end Welding
end
end ANNS.ChapterIII.Dynamics
