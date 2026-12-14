module

public import ANNS.ChapterI.EllipticCutPairing

/-! # The localization inequality for a smooth L² solution of the negative eigenvalue equation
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

open scoped Bundle
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable (Q : C.DifferentialOperator 2) {s : C.compatible}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] [T2Space M]
    [BorelSpace M] [IsLocallyFiniteMeasure μ] [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem cutoff_crude (hs : Q.map s = -s) (ht : C.SymmetricOnTests g μ Q)
    (hc : HasCompactSupport a) :
    C.paired g μ (Q.map (C.realCut ha (C.realCut ha s))) s =
      -C.paired g μ (C.realCut ha s) (C.realCut ha s) := by
  have h := C.realCut_test ha hc (subset_univ _) (C.realCut ha s)
  rw [← C.paired_swap g μ s,← ht _ _ h,hs,C.paired_neg,map_neg,C.paired_swap,C.paired_cut]

theorem localization_bound (hq : C.LaplaceType Q) (ht : C.SymmetricOnTests g μ Q)
    (hp : C.NonnegativeOnTests g μ Q) (hs : Q.map s = -s)
    (h₁ : HasCompactSupport a) (h₂ : HasCompactSupport b) {ε : ℝ}
    (hd : ∀ x,‖scalarDerivative (n := n) a x‖^2 ≤ ε^2 * (b x)^2) :
    (C.paired g μ (C.realCut ha s) (C.realCut ha s)).re ≤
      ε^2 * (C.paired g μ (C.realCut hb s) (C.realCut hb s)).re := by
  let t := C.realCut ha s
  let u := C.realCut hb s
  let w := C.realCut ha t
  have h1 : C.TestOn univ t := C.realCut_test ha h₁ (subset_univ _) _
  have h2 : C.TestOn univ u := C.realCut_test hb h₂ (subset_univ _) _
  have hw : C.TestOn univ w := C.realCut_test ha h₁ (subset_univ _) _
  have h3 : C.TestOn univ (Q.map w) :=
    testOn_univ.mpr (C.compactDifferentialOperator Q ⟨w,testOn_univ.mp hw⟩).property
  have i1 := (C.paired_integrable g μ (s := Q.map t) (.inr h1)).re
  have i2 := (C.paired_integrable g μ (f := t) (.inl h1)).re
  have i3 := (C.paired_integrable g μ (f := s) (.inl h3)).re
  have i4 := (C.paired_integrable g μ (f := u) (.inl h2)).re
  have he : (∫ x,2 * (C.pointPair g (Q.map t) t x).re + (C.pointPair g t t x).re ∂μ) ≤
      ∫ x,(C.pointPair g (Q.map w) s x).re + (2 * ε^2) * (C.pointPair g u u x).re ∂μ := by
    refine integral_mono ((i1.const_mul _).add i2) (i3.add (i4.const_mul _)) ?_
    intro x
    dsimp only [t,w,u]
    rw [C.localization_identity g ha Q hq s hs x,C.pointCut_sq g hb]
    apply add_le_add le_rfl
    rw [← mul_assoc (2 * ε^2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hd x]) (sq_nonneg _)
  simp only [RCLike.re_eq_complex_re] at i1 i2 i3 i4
  rw [integral_add (i1.const_mul _) i2,integral_add i3 (i4.const_mul _),
    integral_const_mul,integral_const_mul,C.paired_real g μ (.inr h1),
    C.paired_real g μ (.inl h1),C.paired_real g μ (.inl h3),C.paired_real g μ (.inl h2)] at he
  have hneg : C.paired g μ (Q.map w) s = -C.paired g μ t t :=
    C.cutoff_crude g μ ha Q hs ht h₁
  rw [hneg,Complex.neg_re] at he
  change (C.paired g μ t t).re ≤ ε^2 * (C.paired g μ u u).re
  nlinarith [hp _ h1]

end ANNS.SmoothBundle.CoordinateCover
