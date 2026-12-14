module

public import ANNS.ChapterI.EllipticCutProducts
public import ANNS.ChapterI.EllipticDefectEquation

/-! # Integral comparisons between compact real cutoffs
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [T2Space M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    [IsLocallyFiniteMeasure μ]
variable {a b : M → ℝ} (ha : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ a)
    (hb : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ b)

theorem paired_real {s t : C.compatible} (h : C.TestOn univ s ∨ C.TestOn univ t) :
    (∫ x,(C.pointPair g s t x).re ∂μ) = (C.paired g μ s t).re := by
  rw [← RCLike.re_eq_complex_re,integral_re (C.paired_integrable g μ h)]
  rfl

omit [T2Space M] [BorelSpace M] [IsLocallyFiniteMeasure μ]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem paired_cut (s t : C.compatible) :
    C.paired g μ (C.realCut ha s) t = C.paired g μ s (C.realCut ha t) := by
  simp only [paired,C.pointCut_left,C.pointCut_right]

theorem paired_cut_mono (s : C.compatible)
    (h₁ : HasCompactSupport a) (h₂ : HasCompactSupport b)
    (hab : ∀ x,(a x)^2 ≤ (b x)^2) :
    (C.paired g μ (C.realCut ha s) (C.realCut ha s)).re ≤
      (C.paired g μ (C.realCut hb s) (C.realCut hb s)).re := by
  have hs := C.realCut_test ha h₁ (subset_univ _) s
  have ht := C.realCut_test hb h₂ (subset_univ _) s
  rw [← C.paired_real g μ (.inl hs),← C.paired_real g μ (.inl ht)]
  apply integral_mono (C.paired_integrable g μ (.inl hs)).re (C.paired_integrable g μ (.inl ht)).re
  intro x
  simp only [RCLike.re_eq_complex_re,C.pointCut_sq]
  exact mul_le_mul_of_nonneg_right (hab x) (sq_nonneg _)

theorem paired_cut_le (s : C.compatible) (hs : C.TestOn univ s)
    (h₁ : HasCompactSupport a) (ha' : ∀ x,a x ∈ Icc 0 1) :
    (C.paired g μ (C.realCut ha s) (C.realCut ha s)).re ≤ (C.paired g μ s s).re := by
  have ht := C.realCut_test ha h₁ (subset_univ _) s
  rw [← C.paired_real g μ (.inl ht),← C.paired_real g μ (.inl hs)]
  apply integral_mono (C.paired_integrable g μ (.inl ht)).re (C.paired_integrable g μ (.inl hs)).re
  intro x
  simp only [RCLike.re_eq_complex_re,C.pointCut_sq,C.pointPair_self]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (ha' x).1 (ha' x).2)

end ANNS.SmoothBundle.CoordinateCover
