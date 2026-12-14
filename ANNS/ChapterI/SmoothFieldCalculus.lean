module

public import ANNS.ChapterI.SmoothFieldTopology
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Continuous differentiation on the compact-open smooth-field topology

Continuity is proved on every actual jet using the currying isometry that
identifies the m-th jet of the derivative with the (m+1)-st jet of the field.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function
open scoped ContDiff

namespace ANNS.SmoothFields

variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

def fderivLM : Space E G →ₗ[ℂ] Space E (E →L[ℝ] G) where
  toFun f := ofContDiff E (E →L[ℝ] G) (fderiv ℝ f.val) ((smooth E G f).fderiv_right (by simp))
  map_add' f g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact fderiv_add ((smooth E G f).differentiable (by simp) x)
      ((smooth E G g).differentiable (by simp) x)
  map_smul' c f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact fderiv_const_smul ((smooth E G f).differentiable (by simp) x) c

theorem fderivLM_apply (f : Space E G) (x : E) :
    (fderivLM E G f).val x=fderiv ℝ f.val x := rfl

def fderivCLM : Space E G →L[ℂ] Space E (E →L[ℝ] G) where
  toLinearMap := fderivLM E G
  cont := by
    apply (continuous_iff E (E →L[ℝ] G) _).mpr
    constructor
    · let R : C(E [×1]→L[ℝ] G,E →L[ℝ] G) :=
        ⟨continuousMultilinearCurryFin1 ℝ E G,(continuousMultilinearCurryFin1 ℝ E G).continuous⟩
      have hc := R.continuous_postcomp.comp (jetCLM E G 1).continuous
      apply hc.congr
      intro f
      apply ContinuousMap.ext
      intro x
      apply ContinuousLinearMap.ext
      intro v
      change continuousMultilinearCurryFin1 ℝ E G (iteratedFDeriv ℝ 1 f.val x) v=fderiv ℝ f.val x v
      rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
      simp
    · intro m
      let R : C(E [×(m+1)]→L[ℝ] G,E [×m]→L[ℝ] (E →L[ℝ] G)) :=
        ⟨continuousMultilinearCurryRightEquiv' ℝ m E G,
          (continuousMultilinearCurryRightEquiv' ℝ m E G).continuous⟩
      have hc := R.continuous_postcomp.comp (jetCLM E G (m+1)).continuous
      apply hc.congr
      intro f
      apply ContinuousMap.ext
      intro x
      change continuousMultilinearCurryRightEquiv' ℝ m E G (iteratedFDeriv ℝ (m+1) f.val x)=
        iteratedFDeriv ℝ m (fderiv ℝ f.val) x
      rw [iteratedFDeriv_succ_eq_comp_right]
      exact (continuousMultilinearCurryRightEquiv' ℝ m E G).apply_symm_apply _

end ANNS.SmoothFields
