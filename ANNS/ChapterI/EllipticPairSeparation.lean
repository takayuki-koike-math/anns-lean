module

public import ANNS.ChapterI.EllipticTestProduct

/-! # Smooth local sections are determined by their pairings with compactly supported tests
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
    [IsLocallyFiniteMeasure μ] {s t f : C.compatible}

variable [μ.IsOpenPosMeasure]

theorem paired_nonneg_zero {s t : C.compatible} (h : C.TestOn univ t)
    (hn : ∀ x,0 ≤ (C.pointPair g s t x).re) (hz : (C.paired g μ s t).re = 0) (x : M) :
    (C.pointPair g s t x).re = 0 := by
  have hi := C.paired_integrable g μ (s := s) (.inr h)
  have he : (∫ x,(C.pointPair g s t x).re ∂μ) = 0 := by
    rw [← RCLike.re_eq_complex_re,integral_re hi]
    exact hz
  have ha : (fun x ↦ (C.pointPair g s t x).re) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hn hi.re).mp he
  exact congrFun ((Continuous.ae_eq_iff_eq μ
    (Complex.continuous_re.comp (C.pointPair_continuous g s t)) continuous_const).mp ha) x

theorem paired_self_zero (hs : C.TestOn univ s) : (C.paired g μ s s).re = 0 ↔ s = 0 := by
  constructor
  · intro hz
    apply C.glue_injective
    funext x
    have he := C.paired_nonneg_zero g μ hs
      (fun y ↦ le_trans (sq_nonneg _) (C.pointPair_self g s y).ge) hz x
    rw [C.pointPair_self] at he
    refine Eq.trans ?_ (show C.glue 0 x = 0 from (C.globalEvaluation x).map_zero).symm
    by_contra hn
    exact (sq_pos_of_pos (g.metricNorm_pos x _ hn)).ne' he
  · rintro rfl
    rw [C.paired_zero,Complex.zero_re]

variable [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem paired_separates {U : Set M} (ho : IsOpen U)
    (h : ∀ f,C.TestOn U f → C.paired g μ s f = C.paired g μ t f)
    (x : M) (hx : x ∈ U) : C.glue s x = C.glue t x := by
  obtain ⟨a,ha,hk,ht,h1,ha'⟩ :=
    compact_cutoff (n := n) isCompact_singleton ho (singleton_subset_iff.mpr hx)
  let f := C.realCut ha (s-t)
  have hf : C.TestOn U f := C.realCut_test ha hk ht _
  have hf' := hf.mono (subset_univ _)
  have hz : C.paired g μ (s-t) f = 0 := by
    rw [C.paired_sub g μ (.inr hf') (.inr hf'),h f hf,sub_self]
  have he (y) : (C.pointPair g (s-t) f y).re = a y * g.metricNorm y (C.glue (s-t) y)^2 := by
    rw [← C.pointPair_swap,← C.pointPair_self]
    unfold pointPair f
    rw [C.realCut_glue,(g.form y).smul_left,Complex.conj_ofReal,map_mul,Complex.conj_ofReal,
      (g.form y).conj_inner_symm,Complex.re_ofReal_mul]
  have h0 := C.paired_nonneg_zero g μ hf'
    (fun y ↦ le_trans (mul_nonneg (ha' y).1 (sq_nonneg _)) (he y).ge) (congrArg Complex.re hz) x
  rw [he,show a x = 1 from interior_subset (h1 (mem_singleton _)),one_mul] at h0
  have hv : C.globalEvaluation x (s-t) = 0 := by
    by_contra hne
    exact (sq_pos_of_pos (g.metricNorm_pos x _ hne)).ne' h0
  rw [map_sub,sub_eq_zero] at hv
  exact hv

end ANNS.SmoothBundle.CoordinateCover
