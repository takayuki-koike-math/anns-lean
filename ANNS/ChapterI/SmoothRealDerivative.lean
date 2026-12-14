module

public import ANNS.ChapterI.SmoothFunctionTopology
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Classical differentiation on C-infinity of the real line

For any compact exhaustion the m-th derivative seminorm of f' equals the
(m+1)-st derivative seminorm of f. This proves the continuity required in
ANNS I.6.50 and Appendix I.6.51(i), for the actual smooth-function topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable (K : CompactCover (univ : Set ℝ))

theorem contDiff_real (f : Space isOpen_univ K) : ContDiff ℝ ∞ f.val :=
  contDiffOn_univ.mp f.property.1

/-- Differentiation of the actual smooth functions. -/
def realDerivLM : Space isOpen_univ K →ₗ[ℂ] Space isOpen_univ K where
  toFun f := ⟨deriv f.val, ((contDiff_infty_iff_deriv.mp (contDiff_real K f)).2).contDiffOn,
    fun x hx ↦ (hx (mem_univ x)).elim⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact deriv_add ((contDiff_real K f).differentiable (by simp) x)
      ((contDiff_real K g).differentiable (by simp) x)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact deriv_const_smul c ((contDiff_real K f).differentiable (by simp) x)

@[simp] theorem realDerivLM_apply (f : Space isOpen_univ K) (x : ℝ) :
    (realDerivLM K f).val x = deriv f.val x := rfl

/-- The precise shift of derivative seminorms, with constant one. -/
theorem seminorm_realDeriv (j m : ℕ) (f : Space isOpen_univ K) :
    seminorm isOpen_univ K (j, m) (realDerivLM K f) =
      seminorm isOpen_univ K (j, m + 1) f := by
  have hnorm (x : K.sets j) :
      ‖jetLinearMap isOpen_univ K j m (realDerivLM K f) x‖ =
        ‖jetLinearMap isOpen_univ K j (m + 1) f x‖ := by
    change ‖iteratedFDerivWithin ℝ m (deriv f.val) univ x.val‖ =
      ‖iteratedFDerivWithin ℝ (m + 1) f.val univ x.val‖
    rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_succ']
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (apply_nonneg _ f)).mpr
    intro x
    rw [hnorm x]
    exact (jetLinearMap isOpen_univ K j (m + 1) f).norm_coe_le_norm x
  · apply (ContinuousMap.norm_le _ (apply_nonneg _ (realDerivLM K f))).mpr
    intro x
    rw [← hnorm x]
    exact (jetLinearMap isOpen_univ K j m (realDerivLM K f)).norm_coe_le_norm x

/-- Classical differentiation is continuous for all compact derivative seminorms. -/
def realDeriv : Space isOpen_univ K →L[ℂ] Space isOpen_univ K where
  toLinearMap := realDerivLM K
  cont := (withSeminorms isOpen_univ K).continuous_of_continuous_comp (realDerivLM K) (by
    rintro ⟨j, m⟩
    have he : (seminorm isOpen_univ K (j, m)).comp (realDerivLM K) =
        seminorm isOpen_univ K (j, m + 1) := by
      ext f
      exact seminorm_realDeriv K j m f
    rw [he]
    exact (withSeminorms isOpen_univ K).continuous_seminorm (j, m + 1))

@[simp] theorem realDeriv_apply (f : Space isOpen_univ K) (x : ℝ) :
    (realDeriv K f).val x = deriv f.val x := rfl

end ANNS.SmoothFunctions
