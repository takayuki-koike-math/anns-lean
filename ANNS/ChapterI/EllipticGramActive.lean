module

public import ANNS.ChapterI.EllipticGramTransfer

/-! # Positive semidefinite contributions from every other active chart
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
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

variable {K U : Set (Chart n)} {G : P.Index → Chart n → Block r}

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

theorem gram_active (h : C.GramFormula P e G) (i j : P.Index) (hne : i ≠ j) :
    C.Contribution P i j (G j) (C.mixedTransition C (P.chart i) (P.chart j)).source
      (fun y ↦ pullBlock |(fderiv ℝ (C.mixedTransition C (P.chart i) (P.chart j)) y).det|
        (G j (C.mixedTransition C (P.chart i) (P.chart j) y)) (C.transferBlock P i j y)) := by
  let φ := C.mixedTransition C (P.chart i) (P.chart j)
  have ht := C.gram_transition_smooth P i j
  have hd := chart_abs_det_smooth φ ht (C.gram_transition_smooth P j i)
  refine ⟨pullBlock_smooth (D := fun y ↦ G j (φ y)) hd
    (fun a b ↦ (h.smooth j a b).comp ht (fun _ hy ↦ (φ.mapsTo hy).1))
    (C.transferBlock_smooth P i j),
    fun y hy ↦ pullBlock_nonneg (abs_nonneg _) (h.positive j _ (φ.mapsTo hy).1),
    fun he ↦ (hne he).elim,?_⟩
  exact fun _ ↦ C.transferBlock_integral P i j (G j)

end ANNS.SmoothBundle.CoordinateCover
