module

public import ANNS.ChapterI.ExteriorTestEnergy
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Positive definite test-form pairing and the harmonic-form criterion

For the actual LF test-form complex with constant Euclidean metric,
harmonic is equivalent to closed and coclosed. Positivity of Haar measure
upgrades almost-everywhere vanishing to pointwise vanishing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Module MeasureTheory TopologicalSpace
open scoped ContDiff Classical ComplexConjugate Distributions

namespace ANNS.ExteriorSymbol
open ExteriorDerivative

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : Basis ι ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (U : Opens E) (p : ℕ)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
theorem testPair_zero_left (a : Tests E ℂ p U) : testPair b μ U p 0 a=0 := by
  simp [testPair,coefficientPair,rawPair]

theorem testPair_self_re_eq_zero (a : Tests E ℂ p U) :
    (testPair b μ U p a a).re=0 ↔ a=0 := by
  constructor
  · intro h
    have hi := testPair_integrable b μ U p a a
    have hz : (∫ x,(coefficientPair b p (a x) (a x)).re ∂μ)=0 := by
      rw [← RCLike.re_eq_complex_re,integral_re hi]
      exact h
    have hae : (fun x ↦ (coefficientPair b p (a x) (a x)).re) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ coefficientPair_self_nonneg b p _) hi.re).mp hz
    have hc : Continuous (fun x ↦ (coefficientPair b p (a x) (a x)).re) :=
      Complex.continuous_re.comp
        (((coefficientPairBilinear b p).continuous.comp a.contDiff.continuous).clm_apply a.contDiff.continuous)
    have he := (Continuous.ae_eq_iff_eq μ hc continuous_const).mp hae
    apply DFunLike.ext
    intro x
    exact (coefficientPair_self_re_eq_zero b p (a x)).mp (congrFun he x)
  · rintro rfl
    rw [testPair_zero_left]
    rfl

theorem testPair_self_eq_zero (a : Tests E ℂ p U) :
    testPair b μ U p a a=0 ↔ a=0 := by
  constructor
  · intro h
    exact (testPair_self_re_eq_zero b μ U p a).mp (congrArg Complex.re h)
  · rintro rfl
    exact testPair_zero_left b μ U p 0

include μ

theorem testLaplace_harmonic_succ (a : Tests E ℂ (p+1) U) :
    testLaplace U b (p+1) a=0 ↔
      testD E ℂ (p+1) U a=0 ∧ testCodifferential U b p a=0 := by
  constructor
  · intro h
    have he := congrArg Complex.re (testLaplace_energy_succ b μ U p a)
    rw [h,testPair_zero_left,Complex.zero_re,Complex.add_re] at he
    have hz := (add_eq_zero_iff_of_nonneg
      (testPair_nonneg b μ U (p+2) (testD E ℂ (p+1) U a))
      (testPair_nonneg b μ U p (testCodifferential U b p a))).mp he.symm
    exact ⟨(testPair_self_re_eq_zero b μ U (p+2) _).mp hz.1,
      (testPair_self_re_eq_zero b μ U p _).mp hz.2⟩
  · rintro ⟨hd,hc⟩
    change testCodifferential U b (p+1) (testD E ℂ (p+1) U a)+
      testD E ℂ p U (testCodifferential U b p a)=0
    rw [hd,hc,map_zero,map_zero,add_zero]

omit p in
theorem testLaplace_harmonic_zero (a : Tests E ℂ 0 U) :
    testLaplace U b 0 a=0 ↔ testD E ℂ 0 U a=0 := by
  constructor
  · intro h
    apply (testPair_self_eq_zero b μ U 1 _).mp
    rw [← testLaplace_energy_zero,h,testPair_zero_left]
  · intro h
    change testCodifferential U b 0 (testD E ℂ 0 U a)=0
    rw [h,map_zero]

end ANNS.ExteriorSymbol
