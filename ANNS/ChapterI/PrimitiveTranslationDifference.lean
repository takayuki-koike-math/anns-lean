module

public import ANNS.ChapterI.GlobalOneFormPrimitive
public import Mathlib.Algebra.Ring.Periodic

/-! # A periodic derivative gives a constant translation difference

The constant is computed at zero. This is the elementary monodromy step
for descending a primitive through the exponential covering.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function
open scoped ContDiff

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem translation_difference_constant {g : E → F} (hg : ContDiff ℝ ∞ g) (a : E)
    (hp : ∀ x,fderiv ℝ g (x+a)=fderiv ℝ g x) (x : E) :
    g (x+a)-g x=g a-g 0 := by
  have hd (z : E) : HasFDerivAt (fun y ↦ g (y+a)-g y) (0 : E →L[ℝ] F) z := by
    have ht : HasFDerivAt (fun y ↦ g (y+a)) (fderiv ℝ g (z+a)) z := by
      have hg' : HasFDerivAt g (fderiv ℝ g (z+a)) (z+a) :=
        (hg.differentiable (by simp) (z+a)).hasFDerivAt
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
        hg'.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const a)
    simpa only [Pi.sub_def,hp z,sub_self] using ht.sub (hg.differentiable (by simp) z).hasFDerivAt
  have h := isOpen_univ.is_const_of_fderiv_eq_zero isPreconnected_univ
    (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt)
    (fun z _ ↦ (hd z).fderiv) (mem_univ x) (mem_univ 0)
  simpa only [zero_add] using h

theorem primitive_periodic {g : E → F} (hg : ContDiff ℝ ∞ g) (a : E)
    (hp : ∀ x,fderiv ℝ g (x+a)=fderiv ℝ g x) (h0 : g a=g 0) : Periodic g a := by
  intro x
  apply sub_eq_zero.mp
  rw [translation_difference_constant hg a hp x,h0,sub_self]

end ANNS.FormHomotopy
