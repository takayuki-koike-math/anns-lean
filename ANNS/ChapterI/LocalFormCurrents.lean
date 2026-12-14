module

public import ANNS.ChapterI.ExteriorPairing
public import ANNS.ChapterI.OrientedTopFormIntegral
public import Mathlib.Analysis.Distribution.TestFunction

/-! # Locally integrable forms define actual currents on a coordinate domain

This is I.8.19 for a trivialized bundle over an open subset of a real vector
space, in every degree. The natural exterior/dual pairing is integrated, and
mathlib's actual test-function LF topology supplies continuity. No arbitrary
pairing or hypothetical integral functional is supplied by the caller.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (ι ⊕ κ) ℝ E) (μ : Measure E) (Ω : TopologicalSpace.Opens E)

abbrev TestForms := TestFunction Ω (Form E (F →L[ℂ] ℂ) κ) ⊤

/-- The actual wedge integrand is integrable for every compactly supported smooth test form. -/
theorem wedge_integrable (α : E → Form E F ι) (hα : LocallyIntegrableOn α Ω μ)
    (η : TestForms (F := F) (κ := κ) Ω) :
    Integrable (fun x ↦ wedgeAlgebraic (α x) (η x) b) μ := by
  simp only [← coefficient_eq_wedge]
  exact η.integrable_bilin (coefficient b).flip hα

/-- The continuous complex-linear functional uses the genuine exterior-product integral. -/
def formCurrent (α : E → Form E F ι) (_hα : LocallyIntegrableOn α Ω μ) :
    StrongDual ℂ (TestForms (F := F) (κ := κ) Ω) :=
  TestFunction.integralAgainstBilinCLM (coefficient b).flip μ α

theorem formCurrent_apply (α : E → Form E F ι) (hα : LocallyIntegrableOn α Ω μ)
    (η : TestForms (F := F) (κ := κ) Ω) :
    formCurrent b μ Ω α hα η = ∫ x,wedgeAlgebraic (α x) (η x) b ∂μ := by
  rw [formCurrent,TestFunction.integralAgainstBilinCLM_eq_integral hα]
  simp only [ContinuousLinearMap.flip_apply,coefficient_eq_wedge]

theorem formCurrent_eq_topFormIntegral (α : E → Form E F ι)
    (hα : LocallyIntegrableOn α Ω μ) (η : TestForms (F := F) (κ := κ) Ω) :
    formCurrent b μ Ω α hα η =
      OrientedTopForm.integral b μ univ (fun x ↦ wedgeAlgebraic (α x) (η x)) := by
  rw [formCurrent_apply,OrientedTopForm.integral,setIntegral_univ]

theorem formCurrent_ae_congr {α β : E → Form E F ι}
    (hα : LocallyIntegrableOn α Ω μ) (hβ : LocallyIntegrableOn β Ω μ)
    (h : α =ᵐ[μ] β) : formCurrent b μ Ω α hα = formCurrent b μ Ω β hβ := by
  ext η
  rw [formCurrent_apply,formCurrent_apply]
  exact integral_congr_ae (h.mono (fun x hx ↦ by dsimp only; rw [hx]))

theorem formCurrent_ae_restrict_congr {α β : E → Form E F ι}
    (hα : LocallyIntegrableOn α Ω μ) (hβ : LocallyIntegrableOn β Ω μ)
    (h : α =ᵐ[μ.restrict Ω] β) : formCurrent b μ Ω α hα = formCurrent b μ Ω β hβ := by
  ext η
  rw [formCurrent_apply,formCurrent_apply]
  change (∀ᵐ x ∂μ.restrict Ω,α x=β x) at h
  rw [ae_restrict_iff' Ω.isOpen.measurableSet] at h
  apply integral_congr_ae
  filter_upwards [h] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [hx hxΩ]
  · have hz : η x=0 := image_eq_zero_of_notMem_tsupport (fun hs ↦ hxΩ (η.tsupport_subset hs))
    simp only [hz,← coefficient_eq_wedge,map_zero]

theorem formCurrent_add {α β : E → Form E F ι}
    (hα : LocallyIntegrableOn α Ω μ) (hβ : LocallyIntegrableOn β Ω μ) :
    formCurrent b μ Ω (α+β) (hα.add hβ) = formCurrent b μ Ω α hα + formCurrent b μ Ω β hβ := by
  ext η
  simp only [formCurrent_apply,Pi.add_apply,← coefficient_eq_wedge,map_add,add_apply]
  exact integral_add (by simpa only [← coefficient_eq_wedge] using wedge_integrable b μ Ω α hα η)
    (by simpa only [← coefficient_eq_wedge] using wedge_integrable b μ Ω β hβ η)

theorem formCurrent_smul (c : ℂ) {α : E → Form E F ι}
    (hα : LocallyIntegrableOn α Ω μ) :
    formCurrent b μ Ω (c • α) (hα.smul c) = c • formCurrent b μ Ω α hα := by
  ext η
  simp only [formCurrent_apply,Pi.smul_apply,← coefficient_eq_wedge,map_smul,smul_apply]
  exact integral_smul c _

/-- The compact-support estimate of I.8.19 in a genuine trivializing coordinate domain. -/
theorem formCurrent_order_zero (α : E → Form E F ι) (hα : LocallyIntegrableOn α Ω μ) :
    ∃ c : ℝ,0 < c ∧ ∀ (K : Compacts E), (K : Set E) ⊆ Ω →
      ∀ (η : TestForms (F := F) (κ := κ) Ω),tsupport η ⊆ K →
        ‖formCurrent b μ Ω α hα η‖ ≤
          (c * ∫ x in K,‖α x‖ ∂μ) * ‖TestFunction.toBoundedContinuousFunctionCLM ℂ η‖ := by
  obtain ⟨c,hc,hbound⟩ := coefficient_bound (F := F) b
  refine ⟨c,hc,?_⟩
  intro K hK η hη
  rw [formCurrent_apply,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (K : Set E)) (fun x hx ↦ by
      have hz : η x=0 := image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (hη hs))
      simp only [hz,← coefficient_eq_wedge,map_zero])]
  have hi := (wedge_integrable b μ Ω α hα η).integrableOn (s := (K : Set E))
  have hαK := hα.integrableOn_compact_subset hK K.isCompact
  calc
    _ ≤ ∫ x in K,‖wedgeAlgebraic (α x) (η x) b‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K,(c * ‖α x‖) * ‖TestFunction.toBoundedContinuousFunctionCLM ℂ η‖ ∂μ := by
      apply integral_mono_ae hi.norm ((hαK.norm.const_mul c).mul_const _)
      exact Eventually.of_forall (fun x ↦ (hbound (α x) (η x)).trans
        (mul_le_mul_of_nonneg_left ((TestFunction.toBoundedContinuousFunctionCLM ℂ η).norm_coe_le_norm x)
          (mul_nonneg hc.le (norm_nonneg _))))
    _ = _ := by rw [integral_mul_const,integral_const_mul]

end ANNS.ExteriorPairing
