module

public import ANNS.ChapterIII.HolomorphicExtension

/-! # ANNS III.2.57. Control of the complex differential on the real slice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

namespace Complexification

theorem norm_compare (A : H n →L[ℂ] ℂ) (B : R n →L[ℝ] ℝ)
    (h : ∀ v : R n, A (includeReal n v) = (B v : ℂ)) : ‖A‖ ≤ 2 * ‖B‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  let u : R n := fun i ↦ (v i).re
  let w : R n := fun i ↦ (v i).im
  have hu : ‖u‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    (Complex.abs_re_le_norm (v i)).trans (norm_le_pi_norm _ i)
  have hw : ‖w‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    (Complex.abs_im_le_norm (v i)).trans (norm_le_pi_norm _ i)
  have e : v = includeReal n u + Complex.I • includeReal n w := by
    ext i
    simpa [includeReal_apply,u,w,mul_comm] using (Complex.re_add_im (v i)).symm
  conv_lhs => rw [e, map_add, map_smul, h, h]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, mul_assoc, two_mul]
  exact add_le_add ((B.le_opNorm u).trans (by gcongr)) ((B.le_opNorm w).trans (by gcongr))

theorem compare_near {f : R n → ℝ} {F : H n → ℂ} {a : R n}
    (hf : AnalyticAt ℝ f a) (hF : AnalyticAt ℂ F (includeReal n a))
    (he : ∀ᶠ x in 𝓝 a, F (includeReal n x) = (f x : ℂ)) :
    ∀ᶠ x in 𝓝 a, ‖fderiv ℂ F (includeReal n x)‖ ≤ 2 * ‖fderiv ℝ f x‖ := by
  filter_upwards [hf.eventually_analyticAt,
    (includeReal n).continuous.continuousAt.eventually hF.eventually_analyticAt,he.eventually_nhds]
    with x hx hx' hy
  exact norm_compare _ _ (real_derivative hx hx' hy)

end Complexification

end ANNS.ChapterIII.Gradient
