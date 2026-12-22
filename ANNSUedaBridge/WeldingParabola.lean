module

public import ANNSUedaBridge.WeldingTouchingDisk

/-! # ANNS III.3.11. A parabolic neighbourhood inside the exterior. -/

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

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

theorem Straightens.cut_parabola (p : Straightens f F L x d) (q : JordanDisk f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:ℂ), C * ‖z‖^2 < z.im → x + d*z ∉ filled f := by
  let T := fun z => x + d*z
  have e : T 0 = x := by simp [T]
  have c : ContDiff ℝ ∞ T := by unfold T; fun_prop
  have t : Tendsto T (𝓝 0) (𝓝 x) := by simpa only [e] using c.continuous.tendsto 0
  have i : HasDerivAt T d 0 := by
    simpa only [mul_one] using! ((hasDerivAt_id' (0:ℂ)).const_mul d).const_add x
  have b : HasDerivAt (L ∘ T) 1 0 := by
    have m : HasDerivAt L d⁻¹ (T 0) := by rw [e];exact p.inverse
    simpa only [inv_mul_cancel₀ p.hd] using m.comp 0 i
  obtain ⟨C,hC,h⟩ := identity_remainder (ContDiffAt.comp 0
    (show ContDiffAt ℝ ∞ L (T 0) by rw [e];exact p.smooth) c.contDiffAt)
    (by rw [comp_apply,e,p.to_zero]) b
  refine ⟨C,hC,?_⟩
  filter_upwards [h,t.eventually (p.identify q)] with z u w a
  apply w.mpr
  have l := (Complex.im_le_norm (z-L (T z)))
  rw [Complex.sub_im,norm_sub_rev] at l
  linarith [l.trans_lt (u.trans_lt a)]

end Welding
end
end ANNS.ChapterIII.Dynamics
