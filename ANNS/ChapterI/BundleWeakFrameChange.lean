module

public import ANNS.ChapterI.LocalWeakFrameChange
public import ANNS.ChapterI.BundleLocalDbarRegularity
public import ANNS.ChapterI.SmoothBundleTransitionBounds

/-! # Actual bundle frame changes for local weak connection equations

The transition matrix is taken from genuine bundle trivializations and
its smoothness is proved by the existing smooth bundle API. The weak
equation is supplied after pulling the old coordinates into the common
base chart. Its transformation to the new fiber frame is a conclusion.
The separate change-of-base-chart rule for weak differential operators
and the global elliptic estimate are not asserted here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Bundle
open scoped Manifold ContDiff

namespace ANNS.SmoothBundle.CoordinateCover
open WeakWirtinger LocalCovariantDbar

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Space n)]
    (C D : CoordinateCover (E := Space n) (r := r) B)

theorem mixed_weak_connection_change (s t : ∀ x,B x)
    (hs : D.LocallyLpSection volume 2 s) (ht : D.LocallyLpSection volume 2 t)
    (k : C.Index) (l : D.Index) (j : Fin n)
    (Γ Λ : Space n → Matrix (Fin r) (Fin r) ℂ)
    (hΓ : ∀ a b,ContinuousOn (fun x ↦ Γ x a b) (C.mixedTransition D k l).source)
    (hchange : ∀ x ∈ (C.mixedTransition D k l).source,
      coefficientDbar j (C.mixedMatrix D k l) x+Λ x*C.mixedMatrix D k l x=
        C.mixedMatrix D k l x*Γ x)
    (hw : HasDerivativeOn (C.mixedTransition D k l).source Γ
      (fun a x ↦ D.sectionCoordinate s l (C.mixedTransition D k l x) a)
      (fun a x ↦ D.sectionCoordinate t l (C.mixedTransition D k l x) a) j) :
    HasDerivativeOn (C.mixedTransition D k l).source Λ
      (fun a x ↦ C.sectionCoordinate s k x a) (fun a x ↦ C.sectionCoordinate t k x a) j := by
  let e := C.mixedTransition D k l
  have hsl (a : Fin r) : LocalLp.On
      (fun x ↦ D.sectionCoordinate s l (e x) a) 2 volume e.source :=
    (SmoothChartLocalLp.localLp_transition_iff (C.chart k) (D.chart l)
      (C.chart_smooth k) (D.chart_smooth l) volume (fun x ↦ D.sectionCoordinate s l x a) 2).mpr
      ((hs l a).mono inter_subset_left)
  have htl (a : Fin r) : LocalLp.On
      (fun x ↦ D.sectionCoordinate t l (e x) a) 2 volume e.source :=
    (SmoothChartLocalLp.localLp_transition_iff (C.chart k) (D.chart l)
      (C.chart_smooth k) (D.chart_smooth l) volume (fun x ↦ D.sectionCoordinate t l x a) 2).mpr
      ((ht l a).mono inter_subset_left)
  have hnew := weak_connection_frame_change e.open_source (C.mixedMatrix D k l) Γ Λ
    (C.mixedMatrix_smooth D k l) hΓ
    (fun a x ↦ D.sectionCoordinate s l (e x) a)
    (fun a x ↦ D.sectionCoordinate t l (e x) a) hsl htl j hchange hw
  apply hnew.congr e.open_source.measurableSet Λ
  · intro a x hx
    exact (C.sectionCoordinate_mixed D s k l hx a).symm
  · intro a x hx
    exact (C.sectionCoordinate_mixed D t k l hx a).symm

end ANNS.SmoothBundle.CoordinateCover
