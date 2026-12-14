module

public import ANNS.ChapterI.EllipticPointProduct
public import ANNS.ChapterI.EllipticSectionCutoff

/-! # Compact supports suffice for integrability and linearity of the Hermitian integral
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

theorem paired_integrable (h : C.TestOn univ s ∨ C.TestOn univ f) :
    Integrable (C.pointPair g s f) μ := by
  apply (C.pointPair_continuous g s f).integrable_of_hasCompactSupport
  rcases h with ⟨K,hK,_,h⟩|⟨K,hK,_,h⟩
  · apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (C.pointPair_vanish g (.inl (h x hn)))
  · apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (C.pointPair_vanish g (.inr (h x hn)))

theorem paired_add (h : C.TestOn univ s ∨ C.TestOn univ f)
    (k : C.TestOn univ t ∨ C.TestOn univ f) :
    C.paired g μ (s+t) f = C.paired g μ s f + C.paired g μ t f := by
  simp only [paired,C.pointPair_add]
  exact integral_add (C.paired_integrable g μ h) (C.paired_integrable g μ k)

theorem paired_sub (h : C.TestOn univ s ∨ C.TestOn univ f)
    (k : C.TestOn univ t ∨ C.TestOn univ f) :
    C.paired g μ (s-t) f = C.paired g μ s f - C.paired g μ t f := by
  simp only [paired,C.pointPair_sub]
  exact integral_sub (C.paired_integrable g μ h) (C.paired_integrable g μ k)

theorem paired_add_right (h : C.TestOn univ s ∨ C.TestOn univ f)
    (k : C.TestOn univ t ∨ C.TestOn univ f) :
    C.paired g μ f (s+t) = C.paired g μ f s + C.paired g μ f t := by
  simp only [paired,C.pointPair_add_right]
  exact integral_add (C.paired_integrable g μ h.symm) (C.paired_integrable g μ k.symm)

theorem paired_nonneg (h : C.TestOn univ s) : 0 ≤ (C.paired g μ s s).re := by
  have hi := C.paired_integrable g μ (s := s) (f := s) (.inl h)
  rw [paired,← RCLike.re_eq_complex_re,← integral_re hi]
  apply integral_nonneg
  intro x
  exact le_trans (sq_nonneg _) (C.pointPair_self g s x).ge

end ANNS.SmoothBundle.CoordinateCover
