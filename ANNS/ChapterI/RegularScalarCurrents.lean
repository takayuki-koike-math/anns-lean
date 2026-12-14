module

public import ANNS.ChapterI.ScalarTestSections
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Locally integrable densities as actual scalar currents, toward ANNS I.8.19

The pairing is the genuine integral against the scalar function represented by
a compactly supported bundle section. Its order-zero estimate proves continuity
on the actual LF topology. Smooth tests separate the density modulo a.e.
equality. General E-valued exterior forms and oriented top-form integration are
separate remaining parts of I.8.19.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    (C : CoordinateCover (E := E) (r := 1) (Trivial M (Fin 1 → ℂ)))
    (μ : Measure M) (f : M → ℂ) (hf : LocallyIntegrable f μ)

include hf

theorem density_mul_test_integrable (φ : C.compactSections) :
    Integrable (fun x ↦ f x * C.scalarFunction φ.val x) μ :=
  hf.integrable_smul_right_of_hasCompactSupport (C.scalarFunction φ.val).continuous
    (C.scalar_hasCompactSupport φ)

def densityIntegralLM (K : CompactExhaustion M) : C.TestSpace K →ₗ[ℂ] ℂ where
  toFun φ := ∫ x,f x * C.scalarFunction φ.val x ∂μ
  map_add' φ ψ := by
    change (∫ x,f x * C.scalarEvaluation x (φ.val+ψ.val) ∂μ) = _
    simp only [map_add,mul_add]
    exact integral_add (C.density_mul_test_integrable μ f hf φ)
      (C.density_mul_test_integrable μ f hf ψ)
  map_smul' a φ := by
    change (∫ x,f x * C.scalarEvaluation x (a • φ.val) ∂μ) = _
    simp only [map_smul,mul_smul_comm]
    exact integral_smul a (fun x ↦ f x * C.scalarFunction φ.val x)

/-- The order-zero bound has the actual L1 norm of the density on the support. -/
theorem densityIntegral_bound (K : CompactExhaustion M) (n : ℕ) (φ : C.supported (K n)) :
    ‖C.densityIntegralLM μ f hf K (C.stageInclusion K n φ)‖ ≤
      (∫ x in K n,‖f x‖ ∂μ) * ‖C.scalarCompact ⟨K n,K.isCompact n⟩ φ.val‖ := by
  change ‖∫ x,f x * C.scalarFunction φ.val x ∂μ‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx ↦ by rw [C.scalar_zero_of_supported φ.val φ.property x hx,mul_zero])]
  have hi := (C.density_mul_test_integrable μ f hf (C.stageLM K n φ)).integrableOn (s := K n)
  have hfi := hf.integrableOn_isCompact (K.isCompact n)
  calc
    _ ≤ ∫ x in K n,‖f x * C.scalarFunction φ.val x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K n,‖f x‖ * ‖C.scalarCompact ⟨K n,K.isCompact n⟩ φ.val‖ ∂μ := by
      apply integral_mono_ae hi.norm (hfi.norm.mul_const _)
      filter_upwards [ae_restrict_mem (K.isCompact n).measurableSet] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((C.scalarCompact ⟨K n,K.isCompact n⟩ φ.val).norm_coe_le_norm ⟨x,hx⟩) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

/-- A locally integrable scalar density defines a continuous functional on the section LF space. -/
def densityCurrent (K : CompactExhaustion M) : C.ScalarCurrents K where
  toLinearMap := C.densityIntegralLM μ f hf K
  cont := by
    apply (C.testSpace_continuous_iff K (C.densityIntegralLM μ f hf K)).mpr
    intro n
    let T := (C.densityIntegralLM μ f hf K).comp (C.stageLM K n)
    let L : Compacts M := ⟨K n,K.isCompact n⟩
    let R := (C.scalarCompact L).comp (C.supported (K n)).subtypeL
    let c : ℝ := ∫ x in K n,‖f x‖ ∂μ
    have hc : 0 ≤ c := integral_nonneg (fun _ ↦ norm_nonneg _)
    let q : Seminorm ℂ (C.supported (K n)) :=
      c.toNNReal • (normSeminorm ℂ C(L,ℂ)).comp R.toLinearMap
    apply (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp T
    intro _
    apply Seminorm.continuous_of_le (q := q)
    · change Continuous (fun φ ↦ (c.toNNReal : ℝ) * ‖R φ‖)
      exact continuous_const.mul (continuous_norm.comp R.continuous)
    · intro φ
      change ‖T φ‖ ≤ (c.toNNReal : ℝ) * ‖R φ‖
      rw [Real.coe_toNNReal _ hc]
      exact C.densityIntegral_bound μ f hf K n φ

theorem densityCurrent_apply (K : CompactExhaustion M) (φ : C.TestSpace K) :
    C.densityCurrent μ f hf K φ = ∫ x,f x * C.scalarFunction φ.val x ∂μ := rfl

theorem densityCurrent_changeCover
    (D : CoordinateCover (E := E) (r := 1) (Trivial M (Fin 1 → ℂ)))
    (K L : CompactExhaustion M) (φ : C.TestSpace K) :
    D.densityCurrent μ f hf L (C.testSpaceChangeCover D K L φ)=C.densityCurrent μ f hf K φ := by
  simp only [densityCurrent_apply]
  congr 1
  funext x
  congr 1
  exact congrArg (fun s : ∀ x : M,Trivial M (Fin 1 → ℂ) x ↦ s x 0)
    (C.testSpaceChangeCover_preserves_section D K L φ)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M]

/-- The kernel is exactly a.e. equality, proved by genuine smooth compactly supported tests. -/
theorem densityCurrent_eq_iff_ae {g : M → ℂ} (hg : LocallyIntegrable g μ)
    (K : CompactExhaustion M) :
    C.densityCurrent μ f hf K=C.densityCurrent μ g hg K ↔ f =ᵐ[μ] g := by
  constructor
  · intro h
    apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ,E) hf hg
    intro ψ hψ hs
    let φ : M → ℂ := fun x ↦ (ψ x : ℂ)
    have hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ φ := Complex.ofRealCLM.contMDiff.comp hψ
    have hφs : HasCompactSupport φ := hs.comp_left (map_zero Complex.ofRealCLM)
    have hh := congrArg (fun T : C.ScalarCurrents K ↦ T (C.scalarTest K φ hφ hφs)) h
    simp only [densityCurrent_apply,C.scalarTest_apply] at hh
    simpa only [φ,Complex.real_smul,mul_comm] using hh
  · intro h
    ext φ
    simp only [densityCurrent_apply]
    exact integral_congr_ae (h.mul ae_eq_rfl)

end ANNS.SmoothBundle.CoordinateCover
