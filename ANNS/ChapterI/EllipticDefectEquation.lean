module

public import ANNS.ChapterI.EllipticDefectDescent
public import ANNS.ChapterI.EllipticTestHilbert

/-! # A shifted range defect solves the actual eigenvalue equation on the whole manifold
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

variable {m : ℕ} (Q : C.DifferentialOperator m)
def SymmetricOnTests : Prop :=
  ∀ u v : C.compatible,C.TestOn univ v → C.paired g μ (Q.map u) v = C.paired g μ u (Q.map v)

def NonnegativeOnTests : Prop :=
  ∀ u : C.compatible,C.TestOn univ u → 0 ≤ (C.paired g μ (Q.map u) u).re

omit [T2Space M] [BorelSpace M] [IsLocallyFiniteMeasure μ]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem paired_neg (s t : C.compatible) :
    C.paired g μ (-s) t = -C.paired g μ s t := by
  simp only [paired,C.pointPair_neg,integral_neg]

variable [μ.IsOpenPosMeasure]
    (L : C.compactSections →ₗ[ℂ] ℂ)

theorem defect_equation [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] (hs : C.SymmetricOnTests g μ Q)
    (he : C.ShiftKernel Q L) (s : C.compatible)
    (hr : ∀ t : C.compactSections,L t = C.paired g μ s t.val) : Q.map s = -s := by
  apply C.glue_injective
  funext x
  refine C.paired_separates g μ isOpen_univ ?_ x (mem_univ _)
  intro t ht
  let v : C.compactSections := ⟨t,testOn_univ.mp ht⟩
  have h := he v
  rw [map_add,hr,hr] at h
  rw [hs s t ht,C.paired_neg]
  exact eq_neg_of_add_eq_zero_left h

def byInner (u : C.TestL2 g μ) : C.compactSections →ₗ[ℂ] ℂ :=
  (innerSL ℂ u).toLinearMap.comp (C.testInclusion g μ)

theorem byInner_bound (u : C.TestL2 g μ) : C.IntegrallyBounded g (C.byInner g μ u) (μ := μ) := by
  refine ⟨‖u‖^2,sq_nonneg _,?_⟩
  intro f
  rw [← C.testInclusion_inner,← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u (C.testInclusion g μ f)) 2

end ANNS.SmoothBundle.CoordinateCover
