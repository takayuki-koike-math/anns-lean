module

public import ANNS.ChapterI.EllipticGramIntegrals
public import ANNS.ChapterI.EllipticGramCover
public import ANNS.ChapterI.EllipticNativeGram

/-! # The local expression theorem for partition metrics on nontrivial bundles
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

theorem hasFrameFormula_of_gram (h : C.GramFormula P e G) : C.HasFrameFormula P e := by
  intro i x hx
  obtain ⟨U,ho,hx',hu,D,hd⟩ := C.gram_neighborhood P e h i hx
  exact ⟨U,ho,hx',hu,_,C.gram_sum_formula P e h i hu hd⟩

theorem native_frame_formula : C.HasFrameFormula P (ContinuousLinearEquiv.refl ℂ _) :=
  C.hasFrameFormula_of_gram P _ (C.native_gram_formula P)

end ANNS.SmoothBundle.CoordinateCover
