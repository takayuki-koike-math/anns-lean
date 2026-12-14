module

public import ANNS.ChapterI.ExponentialSmoothDescent
public import ANNS.ChapterI.PrimitiveTranslationDifference
public import ANNS.ChapterI.AngularPeriod

/-! # The actual primitive of a closed one-form lifted to the exponential cover

The pullback is smooth on the whole plane and closed, so the radial
Poincare operator gives a smooth scalar primitive. Its derivative is
periodic by direct calculation with the exponential map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function ContinuousAlternatingMap
open scoped ContDiff Topology

namespace ANNS.PuncturedDeRham

abbrev OneForm := ℂ [⋀^Fin 1]→L[ℝ] ℂ

def turn : ℂ := 2*Real.pi*Complex.I

def lift (η : ℂ → OneForm) : ℂ → OneForm := FormPullback.pullback Complex.exp η

theorem lift_apply (η : ℂ → OneForm) (z : ℂ) (v : Fin 1 → ℂ) :
    lift η z v=η (Complex.exp z) (fun i ↦ Complex.exp z*v i) := by
  unfold lift FormPullback.pullback
  rw [(Complex.hasStrictFDerivAt_exp_real z).hasFDerivAt.fderiv]
  rfl

theorem lift_smooth {η : ℂ → OneForm} (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) :
    ContDiff ℝ ∞ (lift η) :=
  contDiffOn_univ.mp (FormPullback.pullback_smooth Complex.exp η isOpen_univ
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).contDiffOn hη (fun z _ ↦ Complex.exp_ne_zero z))

theorem lift_closed {η : ℂ → OneForm} (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0})
    (hc : ∀ z,z ≠ 0 → extDeriv η z=0) (z : ℂ) : extDeriv (lift η) z=0 := by
  rw [lift,FormPullback.pullback_extDeriv Complex.exp η
    ((hη.contDiffAt (isOpen_ne.mem_nhds (Complex.exp_ne_zero z))).differentiableAt (by simp))
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).contDiffAt]
  unfold FormPullback.pullback
  rw [hc _ (Complex.exp_ne_zero z)]
  ext v
  rfl

theorem lift_periodic (η : ℂ → OneForm) : Periodic (lift η) turn := by
  intro z
  ext v
  simp [lift_apply,Complex.exp_add,turn,Complex.exp_two_pi_mul_I]

def coverPrimitive (η : ℂ → OneForm) : ℂ → ℂ := FormHomotopy.scalarPrimitive (lift η)

theorem coverPrimitive_smooth {η : ℂ → OneForm} (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) :
    ContDiff ℝ ∞ (coverPrimitive η) := FormHomotopy.scalarPrimitive_smooth (lift_smooth hη)

theorem coverPrimitive_fderiv {η : ℂ → OneForm} (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0})
    (hc : ∀ z,z ≠ 0 → extDeriv η z=0) (z v : ℂ) :
    fderiv ℝ (coverPrimitive η) z v=η (Complex.exp z) (fun _ ↦ Complex.exp z*v) := by
  exact (FormHomotopy.scalarPrimitive_fderiv (lift_smooth hη) (lift_closed hη hc) z v).trans
    (lift_apply η z (fun _ ↦ v))

theorem coverPrimitive_derivative_periodic {η : ℂ → OneForm}
    (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) (hc : ∀ z,z ≠ 0 → extDeriv η z=0) (z : ℂ) :
    fderiv ℝ (coverPrimitive η) (z+turn)=fderiv ℝ (coverPrimitive η) z := by
  ext v
  simp [coverPrimitive_fderiv hη hc,Complex.exp_add,turn,Complex.exp_two_pi_mul_I]

end ANNS.PuncturedDeRham
