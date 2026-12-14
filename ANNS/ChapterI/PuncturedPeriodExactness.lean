module

public import ANNS.ChapterI.PuncturedPeriodMonodromy

/-! # I.8.48: zero circle period is exactly the obstruction to a primitive

The primitive is constructed on the exponential cover and descended using
the proved monodromy formula. Its derivative on C* is recovered by the
actual chain rule and the invertible derivative of the exponential map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory
open scoped ContDiff Topology

namespace ANNS.PuncturedDeRham
open AngularForm

def descendedPrimitive (η : ℂ → OneForm) : ℂ → ℂ :=
  ExponentialDescent.descend (coverPrimitive η)

theorem descendedPrimitive_smooth {η : ℂ → OneForm}
    (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) (hc : ∀ z,z ≠ 0 → extDeriv η z=0)
    (hp : period η=0) : ContDiffOn ℝ ∞ (descendedPrimitive η) {z : ℂ | z ≠ 0} :=
  ExponentialDescent.descend_smooth _ (coverPrimitive_smooth hη)
    (primitive_equal_on_fibers hη hc hp)

theorem descendedPrimitive_fderiv {η : ℂ → OneForm}
    (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) (hc : ∀ z,z ≠ 0 → extDeriv η z=0)
    (hp : period η=0) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (descendedPrimitive η) z v=η z (fun _ ↦ v) := by
  have he : (fun w ↦ descendedPrimitive η (Complex.exp w))=coverPrimitive η :=
    funext (ExponentialDescent.descend_exp _ (primitive_equal_on_fibers hη hc hp))
  have hf : DifferentiableAt ℝ (descendedPrimitive η) (Complex.exp (Complex.log z)) :=
    ((descendedPrimitive_smooth hη hc hp).contDiffAt
      (isOpen_ne.mem_nhds (Complex.exp_ne_zero _))).differentiableAt (by simp)
  have hd := hf.hasFDerivAt.comp (Complex.log z)
    (Complex.hasStrictFDerivAt_exp_real (Complex.log z)).hasFDerivAt
  have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L (z⁻¹*v)) hd.fderiv
  change fderiv ℝ (fun w ↦ descendedPrimitive η (Complex.exp w)) (Complex.log z) (z⁻¹*v)=
    fderiv ℝ (descendedPrimitive η) (Complex.exp (Complex.log z))
      (Complex.exp (Complex.log z)*(z⁻¹*v)) at h
  rw [he,coverPrimitive_fderiv hη hc,Complex.exp_log hz] at h
  simpa only [mul_inv_cancel_left₀ hz] using h.symm

theorem exact_period_zero {η : ℂ → OneForm} (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0})
    {f : ℂ → ℂ} (hf : ∀ z,z ≠ 0 → DifferentiableAt ℝ f z)
    (hd : ∀ z,z ≠ 0 → ∀ v,fderiv ℝ f z v=η z (fun _ ↦ v)) : period η=0 := by
  have ht (t : ℝ) : HasDerivAt (fun s ↦ f (circle s))
      (η (circle t) (fun _ ↦ circle t*turn)) t := by
    have h := (hf (circle t) (circle_ne_zero t)).hasFDerivAt.comp_hasDerivAt t (circle_hasDerivAt t)
    rw [hd _ (circle_ne_zero t)] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ ht t) ((period_integrand_continuous hη).intervalIntegrable 0 1)
  simpa only [period,circle_one,circle_zero,sub_self] using h

theorem period_zero_iff_exact {η : ℂ → OneForm}
    (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) (hc : ∀ z,z ≠ 0 → extDeriv η z=0) :
    period η=0 ↔ ∃ f : ℂ → ℂ,ContDiffOn ℝ ∞ f {z : ℂ | z ≠ 0} ∧
      ∀ z,z ≠ 0 → ∀ v,fderiv ℝ f z v=η z (fun _ ↦ v) := by
  constructor
  · intro hp
    exact ⟨descendedPrimitive η,descendedPrimitive_smooth hη hc hp,
      fun _ hz v ↦ descendedPrimitive_fderiv hη hc hp hz v⟩
  · rintro ⟨f,hf,hd⟩
    exact exact_period_zero hη (fun _ hz ↦
      (hf.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)) hd

end ANNS.PuncturedDeRham
