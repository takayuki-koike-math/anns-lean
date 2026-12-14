module

public import ANNS.ChapterI.RealDistributions

/-! # Regular distributions, classical derivatives, and the Heaviside function

The integral pairing separates continuous functions, and its distributional
derivative agrees with the classical derivative for C¹ functions. These are
the analytic assertions in ANNS I.6.50 and Appendix I.6.51(i).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.Distribution.RealLine

/-- Equal regular distributions come from equal functions almost everywhere. -/
theorem regular_eq_iff_ae {f g : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    regular f hf = regular g hg ↔ f =ᵐ[volume] g := by
  constructor
  · intro h
    apply ae_eq_of_integral_contDiff_smul_eq hf hg
    intro ψ hψ hs
    let φ : Tests :=
      ⟨fun x ↦ (ψ x : ℂ), Complex.ofRealCLM.contDiff.comp hψ,
        hs.comp_left (map_zero Complex.ofRealCLM), subset_univ _⟩
    have hh := congrArg (fun u : Space ↦ u φ) h
    rw [regular_apply, regular_apply] at hh
    simpa only [φ, TestFunction.coe_mk, Complex.real_smul, mul_comm] using hh
  · intro h
    ext φ
    rw [regular_apply, regular_apply]
    exact integral_congr_ae (h.mul ae_eq_rfl)

/-- The injectivity required in I.6.51(i), already for continuous functions. -/
theorem regular_continuous_injective {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : regular f hf.locallyIntegrable = regular g hg.locallyIntegrable) : f = g :=
  (hf.ae_eq_iff_eq volume hg).mp ((regular_eq_iff_ae _ _).mp h)

/-- The Appendix's integration-by-parts identity on the full real line. -/
theorem integration_by_parts {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (φ : Tests) :
    ∫ x, f x * deriv φ x = - ∫ x, deriv f x * φ x := by
  have hp : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  apply integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hp.differentiable one_ne_zero x).hasDerivAt)
  · exact (hf.continuous.mul (hp.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.deriv.mul_left
  · exact ((hf.continuous_deriv le_rfl).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  · exact (hf.continuous.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left

/-- I.6.50: distributional differentiation extends ordinary C¹ differentiation. -/
theorem derivative_regular {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    derivative (regular f hf.continuous.locallyIntegrable) =
      regular (deriv f) (hf.continuous_deriv le_rfl).locallyIntegrable := by
  ext φ
  rw [derivative_apply, regular_apply, regular_apply]
  simp_rw [testDeriv_apply]
  rw [integration_by_parts hf φ, neg_neg]

/-- The exact function in I.6.51(ii): zero for x ≤ 0, one for x > 0. -/
def heavisideFunction : ℝ → ℂ := (Ioi 0).indicator (fun _ ↦ 1)

theorem heaviside_locallyIntegrable : LocallyIntegrable heavisideFunction volume :=
  continuous_const.locallyIntegrable.indicator measurableSet_Ioi

/-- The positive-half-line integral really is the regular distribution of Heaviside. -/
theorem regular_heaviside : regular heavisideFunction heaviside_locallyIntegrable = heaviside := by
  ext φ
  rw [regular_apply, heaviside_apply]
  have he : (fun x ↦ heavisideFunction x * φ x) = (Ioi 0).indicator (fun x ↦ φ x) := by
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [heavisideFunction, hx]
  rw [he, integral_indicator measurableSet_Ioi]

/-- Mini-Exercise I.6.51(ii), explicitly starting from its locally integrable function. -/
theorem derivative_heavisideFunction :
    derivative (regular heavisideFunction heaviside_locallyIntegrable) = delta 0 := by
  rw [regular_heaviside, derivative_heaviside]

end ANNS.Distribution.RealLine
