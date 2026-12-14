module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth descent through the actual complex exponential covering

A smooth function constant on exponential fibers descends smoothly to C*.
The global representative uses the principal logarithm, but its smoothness
is proved using translated local logarithms, including along the branch cut.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter
open scoped ContDiff Topology

namespace ANNS.ExponentialDescent

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def descend (g : ℂ → F) (z : ℂ) : F := g (Complex.log z)

def localLog (a : ℂ) (z : ℂ) : ℂ := Complex.log (z/a)+Complex.log a

theorem exp_localLog {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    Complex.exp (localLog a z)=z := by
  rw [localLog,Complex.exp_add,Complex.exp_log (div_ne_zero hz ha),Complex.exp_log ha,
    div_mul_cancel₀ _ ha]

theorem localLog_smooth {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ (localLog a) a := by
  have hl : ContDiffAt ℝ ∞ Complex.log (a/a) :=
    (Complex.contDiffAt_log (by simp [div_self ha])).restrict_scalars ℝ
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z/a) a := contDiffAt_id.div_const a
  have hc : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Complex.log (z/a)) a :=
    ContDiffAt.comp (f := fun z : ℂ ↦ z/a) a hl hd
  exact hc.add contDiffAt_const

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem descend_exp (g : ℂ → F)
    (hg : ∀ z w,Complex.exp z=Complex.exp w → g z=g w) (z : ℂ) :
    descend g (Complex.exp z)=g z :=
  hg _ _ (Complex.exp_log (Complex.exp_ne_zero z))

theorem descend_smooth (g : ℂ → F) (hs : ContDiff ℝ ∞ g)
    (hg : ∀ z w,Complex.exp z=Complex.exp w → g z=g w) :
    ContDiffOn ℝ ∞ (descend g) {z : ℂ | z ≠ 0} := by
  intro a ha
  apply ContDiffAt.contDiffWithinAt
  have he : descend g =ᶠ[𝓝 a] fun z ↦ g (localLog a z) := by
    filter_upwards [isOpen_ne.mem_nhds ha] with z hz
    exact hg _ _ ((Complex.exp_log hz).trans (exp_localLog ha hz).symm)
  exact ((hs.contDiffAt.comp a (localLog_smooth ha)).congr_of_eventuallyEq he)

end ANNS.ExponentialDescent
