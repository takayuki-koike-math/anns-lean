module

public import ANNS.ChapterI.ExteriorHermitianBilinear
public import ANNS.ChapterI.CompactBilinearAdjoint

/-! # Actual all-degree formal adjoints for constant Euclidean metrics

The finite-basis coefficient Hermitian pairing makes the actual coordinate
codifferential the formal adjoint of the actual Frechet exterior derivative.
Only the second form has compact support. The basis specifies the constant
metric; neither a formal-adjoint identity nor integrability is an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Function Module MeasureTheory
open scoped ContDiff Classical

namespace ANNS.ExteriorSymbol

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : Basis ι ℝ E) (p : ℕ)

theorem coefficientPair_extDeriv (a : E → E [⋀^Fin p]→L[ℝ] ℂ)
    (c : E [⋀^Fin (p+1)]→L[ℝ] ℂ) (x : E) :
    coefficientPair b (p+1) (extDeriv a x) c=
      ∑ i,coefficientPair b p (fderiv ℝ a x (b i)) (contractionCLM (b i) p c) := by
  rw [extDeriv_coordinate b]
  change coefficientPairBilinear b (p+1) (∑ i,_) c= _
  rw [map_sum]
  simp only [_root_.sum_apply,coefficientPairBilinear_apply,coefficientPair_wedge]

theorem coefficientPair_codifferential (a : E [⋀^Fin p]→L[ℝ] ℂ)
    (c : E → E [⋀^Fin (p+1)]→L[ℝ] ℂ) (x : E) :
    coefficientPair b p a (coordinateCodifferential b p c x)=
      ∑ i,coefficientPair b p a (-contractionCLM (b i) p (fderiv ℝ c x (b i))) := by
  change coefficientPairBilinear b p a (-∑ i,_)=
    ∑ i,coefficientPairBilinear b p a (-_)
  simp only [map_neg,map_sum,Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem contraction_directional {c : E → E [⋀^Fin (p+1)]→L[ℝ] ℂ} {x : E}
    (hc : DifferentiableAt ℝ c x) (v w : E) :
    fderiv ℝ (fun y ↦ contractionCLM v p (c y)) x w=
      contractionCLM v p (fderiv ℝ c x w) := by
  have hd := (((contractionCLM (F := ℂ) v p).restrictScalars ℝ).hasFDerivAt.comp x hc.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℂ ↦ L w) hd

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem coefficientPair_directional_adjoint
    {a c : E → E [⋀^Fin p]→L[ℝ] ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (hK : HasCompactSupport c) (v : E) :
    (∫ x,coefficientPair b p (fderiv ℝ a x v) (c x) ∂μ)=
      ∫ x,coefficientPair b p (a x) (-fderiv ℝ c x v) ∂μ :=
  CompactBilinearAdjoint.directional_adjoint μ (coefficientPairBilinear b p) ha hc hK v

theorem extDeriv_formal_adjoint
    {a : E → E [⋀^Fin p]→L[ℝ] ℂ} {c : E → E [⋀^Fin (p+1)]→L[ℝ] ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (hK : HasCompactSupport c) :
    (∫ x,coefficientPair b (p+1) (extDeriv a x) (c x) ∂μ)=
      ∫ x,coefficientPair b p (a x) (coordinateCodifferential b p c x) ∂μ := by
  have hdc (i : ι) : Continuous (fun x ↦ fderiv ℝ c x (b i)) :=
    (hc.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hda (i : ι) : Continuous (fun x ↦ fderiv ℝ a x (b i)) :=
    (ha.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hKc (i : ι) : HasCompactSupport (fun x ↦ contractionCLM (b i) p (c x)) :=
    hK.comp_left (map_zero (contractionCLM (F := ℂ) (b i) p))
  have hKdc (i : ι) : HasCompactSupport
      (fun x ↦ -contractionCLM (b i) p (fderiv ℝ c x (b i))) :=
    ((hK.fderiv ℝ).comp_left
      (g := fun L : E →L[ℝ] E [⋀^Fin (p+1)]→L[ℝ] ℂ ↦ contractionCLM (b i) p (L (b i)))
      (by simp)).neg
  simp_rw [coefficientPair_extDeriv b p,coefficientPair_codifferential b p]
  have hi₁ (i : ι) : Integrable
      (fun x ↦ coefficientPair b p (fderiv ℝ a x (b i)) (contractionCLM (b i) p (c x))) μ :=
    CompactBilinearAdjoint.integrable μ (coefficientPairBilinear b p) (hda i)
      ((contractionCLM (F := ℂ) (b i) p).continuous.comp hc.continuous) (hKc i)
  have hi₂ (i : ι) : Integrable
      (fun x ↦ coefficientPair b p (a x) (-contractionCLM (b i) p (fderiv ℝ c x (b i)))) μ :=
    CompactBilinearAdjoint.integrable μ (coefficientPairBilinear b p) ha.continuous
      (((contractionCLM (F := ℂ) (b i) p).continuous.comp (hdc i)).neg) (hKdc i)
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hi₁ i),
    integral_finsetSum Finset.univ (fun i _ ↦ hi₂ i)]
  apply Finset.sum_congr rfl
  intro i _
  have h := coefficientPair_directional_adjoint b p μ ha
    (((contractionCLM (F := ℂ) (b i) p).restrictScalars ℝ).contDiff.comp hc) (hKc i) (b i)
  simp only [ContinuousLinearMap.coe_restrictScalars',Function.comp_def] at h
  rw [h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by
    change coefficientPair b p (a x)
      (-(fderiv ℝ (fun y ↦ contractionCLM (b i) p (c y)) x (b i)))=
      coefficientPair b p (a x) (-(contractionCLM (b i) p (fderiv ℝ c x (b i))))
    rw [contraction_directional p (hc.differentiable (by simp) x)])

end ANNS.ExteriorSymbol
