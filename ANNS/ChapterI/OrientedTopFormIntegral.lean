module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Oriented integrals of complex top forms in a coordinate domain, toward I.8.19

The integral is a Bochner integral of the actual top-form coefficient. The
Jacobian rule is proved for arbitrary complex-valued alternating forms and is
combined with mathlib's change of variables, including the integrability iff.
This is the local ingredient; global oriented atlas gluing is not asserted here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory

namespace ANNS.OrientedTopForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)

/-- The determinant coefficient formula also holds for complex-valued real forms. -/
theorem eq_det_smulRight (ω : E [⋀^ι]→ₗ[ℝ] ℂ) : ω = b.det.smulRight (ω b) := by
  apply b.ext_alternating
  intro i hi
  let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
  change ω (b ∘ σ) = (b.det.smulRight (ω b)) (b ∘ σ)
  simp [AlternatingMap.map_perm,Module.Basis.det_self]

theorem pullback_coefficient (ω : E [⋀^ι]→ₗ[ℝ] ℂ) (L : E →ₗ[ℝ] E) :
    ω (L ∘ b) = L.det • ω b := by
  conv_lhs => rw [eq_det_smulRight b ω]
  simp [Module.Basis.det_comp,Module.Basis.det_self]

def pullback (φ : E → E) (ω : E → E [⋀^ι]→ₗ[ℝ] ℂ) (x : E) : E [⋀^ι]→ₗ[ℝ] ℂ :=
  (ω (φ x)).compLinearMap (fderiv ℝ φ x).toLinearMap

theorem pullback_apply (φ : E → E) (ω : E → E [⋀^ι]→ₗ[ℝ] ℂ) (x : E) :
    pullback φ ω x b = (fderiv ℝ φ x).det • ω (φ x) b :=
  pullback_coefficient b (ω (φ x)) (fderiv ℝ φ x).toLinearMap

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def integral (S : Set E) (ω : E → E [⋀^ι]→ₗ[ℝ] ℂ) : ℂ := ∫ x in S,ω x b ∂μ

theorem integral_pullback (e : OpenPartialHomeomorph E E)
    (he : DifferentiableOn ℝ e e.source)
    (hpos : ∀ x ∈ e.source,0 < (fderiv ℝ e x).det)
    (ω : E → E [⋀^ι]→ₗ[ℝ] ℂ) :
    integral b μ e.source (pullback e ω) = integral b μ e.target ω := by
  unfold integral
  rw [integral_target_eq_integral_abs_det_fderiv_smul μ
    (fun x hx ↦ ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt)]
  apply setIntegral_congr_fun e.open_source.measurableSet
  intro x hx
  dsimp only
  rw [pullback_apply,abs_of_pos (hpos x hx)]

theorem integrable_pullback_iff (e : OpenPartialHomeomorph E E)
    (he : DifferentiableOn ℝ e e.source)
    (hpos : ∀ x ∈ e.source,0 < (fderiv ℝ e x).det)
    (ω : E → E [⋀^ι]→ₗ[ℝ] ℂ) :
    IntegrableOn (fun x ↦ pullback e ω x b) e.source μ ↔
      IntegrableOn (fun x ↦ ω x b) e.target μ := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
    e.open_source.measurableSet
    (fun x hx ↦ ((he x hx).differentiableAt
      (e.open_source.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) e.injOn (fun x ↦ ω x b)
  rw [e.image_source_eq_target] at h
  rw [h]
  apply integrableOn_congr_fun
  · intro x hx
    dsimp only
    rw [pullback_apply,abs_of_pos (hpos x hx)]
  · exact e.open_source.measurableSet

/-- Reversing orientation changes the sign of the top-form integral. -/
theorem integral_pullback_reversing (e : OpenPartialHomeomorph E E)
    (he : DifferentiableOn ℝ e e.source)
    (hneg : ∀ x ∈ e.source,(fderiv ℝ e x).det < 0)
    (ω : E → E [⋀^ι]→ₗ[ℝ] ℂ) :
    integral b μ e.source (pullback e ω) = -integral b μ e.target ω := by
  unfold integral
  rw [integral_target_eq_integral_abs_det_fderiv_smul μ
    (fun x hx ↦ ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt),
    ← integral_neg]
  apply setIntegral_congr_fun e.open_source.measurableSet
  intro x hx
  dsimp only
  rw [pullback_apply,abs_of_neg (hneg x hx),neg_smul,neg_neg]

end ANNS.OrientedTopForm
