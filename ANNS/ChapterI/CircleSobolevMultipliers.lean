module

public import ANNS.ChapterI.CircleChartCompletion
public import ANNS.ChapterI.CircleSmoothOperators

/-! # Smooth multiplication on the actual circle Sobolev scale

The operator norm bound is derived from Leibniz and Parseval. A nowhere
zero smooth coefficient has a smooth reciprocal, and the extended
multiplication operators are mutual inverses on every Sobolev order.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem smoothMultiply_fourier_bound (k : ℕ) (a : smoothCircle) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : smoothCircle,
      ‖smoothFourierLM k (smoothMultiplyLM a f)‖ ≤ c*‖smoothFourierLM k f‖ := by
  obtain ⟨c,hc,hb⟩ := PeriodicBounds.exists_energy_mul_bound (2*Real.pi) circle_period_pos.le
    (smoothCircle_contDiff a) k
  refine ⟨Real.sqrt c,Real.sqrt_nonneg _,?_⟩
  intro f
  have h := hb _ (smoothCircle_contDiff f)
  change PeriodicBounds.energy (2*Real.pi) k
    (fun t : ℝ ↦ (smoothMultiplyLM a f).val (t : AddCircle (2*Real.pi))) ≤ _ at h
  rw [CircleStandard.periodic_energy_fourier_norm,CircleStandard.periodic_energy_fourier_norm] at h
  have hsq : ‖smoothFourierLM k (smoothMultiplyLM a f)‖^2 ≤ c*‖smoothFourierLM k f‖^2 := by
    nlinarith [circle_period_pos]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _))).mp
  simpa only [mul_pow,Real.sq_sqrt hc] using hsq

def multiplierPre (k : ℕ) (a : smoothCircle) : SmoothPeriodicPreHilbert k →L[ℂ] SmoothPeriodicPreHilbert k :=
  ((smoothPeriodicSection k).comp ((smoothMultiplyLM a).comp
    (CircleStandard.periodicSectionEquiv k).symm.toLinearMap)).mkContinuous
      (smoothMultiply_fourier_bound k a).choose (by
        intro v
        obtain ⟨f,rfl⟩ := (smoothPeriodicSection_bijective k).2 v
        change ‖smoothFourierLM k (smoothMultiplyLM a
          ((CircleStandard.periodicSectionEquiv k).symm (CircleStandard.periodicSectionEquiv k f)))‖ ≤ _
        rw [LinearEquiv.symm_apply_apply]
        exact (smoothMultiply_fourier_bound k a).choose_spec.2 f)

def multiplier (k : ℕ) (a : smoothCircle) : Space k →L[ℂ] Space k :=
  (periodicCompletionEquiv k).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((multiplierPre k a).completion.comp
      (periodicCompletionEquiv k).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem multiplier_smooth (k : ℕ) (a f : smoothCircle) :
    multiplier k a (smoothFourierLM k f)=smoothFourierLM k (smoothMultiplyLM a f) := by
  have he : (periodicCompletionEquiv k).symm (smoothFourierLM k f)=smoothPeriodicInclusion k f :=
    (periodicCompletionEquiv k).symm_apply_eq.mpr (periodicCompletionEquiv_inclusion k f).symm
  change periodicCompletionEquiv k ((multiplierPre k a).completion
    ((periodicCompletionEquiv k).symm (smoothFourierLM k f)))=_
  rw [he]
  change periodicCompletionEquiv k ((multiplierPre k a).completion ↑(smoothPeriodicSection k f))=_
  rw [ContinuousLinearMap.completion_apply_coe]
  have hp : multiplierPre k a (smoothPeriodicSection k f)=smoothPeriodicSection k (smoothMultiplyLM a f) := by
    change smoothPeriodicSection k (smoothMultiplyLM a
      ((CircleStandard.periodicSectionEquiv k).symm (CircleStandard.periodicSectionEquiv k f)))=_
    rw [LinearEquiv.symm_apply_apply]
  rw [hp]
  exact periodicCompletionEquiv_inclusion k (smoothMultiplyLM a f)

theorem multiplier_lower {k l : ℕ} (hkl : k ≤ l) (a : smoothCircle) (u : Space l) :
    lower hkl (multiplier l a u)=multiplier k a (lower hkl u) := by
  refine (smoothFourierLM_dense l).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  have hl (g : smoothCircle) : lower hkl (smoothFourierLM l g)=smoothFourierLM k g := by
    apply coefficient_injective k
    funext n
    rw [lower_coefficient,smoothFourierLM_coefficient,smoothFourierLM_coefficient]
  rw [multiplier_smooth,hl,hl,multiplier_smooth]

def reciprocal (a : smoothCircle) (ha : ∀ x,a.val x ≠ 0) : smoothCircle :=
  ⟨⟨fun x ↦ (a.val x)⁻¹,a.val.continuous.inv₀ ha⟩,
    (smoothCircle_contDiff a).inv (fun t ↦ ha (t : AddCircle (2*Real.pi)))⟩

theorem multiplier_reciprocal (k : ℕ) (a : smoothCircle) (ha : ∀ x,a.val x ≠ 0) (u : Space k) :
    multiplier k (reciprocal a ha) (multiplier k a u)=u := by
  refine (smoothFourierLM_dense k).induction ?_ (isClosed_eq (by fun_prop) continuous_id) u
  rintro _ ⟨f,rfl⟩
  rw [multiplier_smooth,multiplier_smooth]
  congr 1
  apply smoothCircle_ext_lift
  intro t
  change (a.val (t : AddCircle (2*Real.pi)))⁻¹*(a.val (t : AddCircle (2*Real.pi))*f.val (t : AddCircle (2*Real.pi)))=_
  rw [← mul_assoc,inv_mul_cancel₀ (ha _),one_mul]

end ANNS.CircleSobolev
