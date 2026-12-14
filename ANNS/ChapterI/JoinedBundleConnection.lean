module

public import ANNS.ChapterI.BundleConnectionExistence
public import ANNS.ChapterI.BundlePrimalConnection

/-! # I.8.22. A common connection on two adapted atlases -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.BundleConnection
open ConnectionForms

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

def joined : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B where
  Index := A.Index ⊕ D.Index
  countable := by
    let := A.countable
    let := D.countable
    infer_instance
  point := Sum.elim A.point D.point
  covers x := by
    obtain ⟨i,hi⟩ := A.covers x
    exact ⟨.inl i,hi⟩

variable (Γ : PrimalAtlas (joined A D))

def onLeft : PrimalAtlas A where
  matrix i := Γ.matrix (Sum.inl i)
  smooth i := Γ.smooth (Sum.inl i)
  gauge i j y hy u := Γ.gauge (Sum.inl i) (Sum.inl j) y hy u

def onRight : PrimalAtlas D where
  matrix i := Γ.matrix (Sum.inr i)
  smooth i := Γ.smooth (Sum.inr i)
  gauge i j y hy u := Γ.gauge (Sum.inr i) (Sum.inr j) y hy u

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem mixed_gauge (i : A.Index) (j : D.Index) (y : E)
    (hy : y ∈ (A.coefficientCover.mixedTransition D.coefficientCover i j).source) (u : E) :
    fderiv ℝ (A.coefficientCover.frameChange D.coefficientCover i j) y u +
      ((onLeft A D Γ).matrix i y u).comp (A.coefficientCover.frameChange D.coefficientCover i j y) =
      (A.coefficientCover.frameChange D.coefficientCover i j y).comp
        ((onRight A D Γ).matrix j (A.coefficientCover.mixedTransition D.coefficientCover i j y)
          (fderiv ℝ (A.coefficientCover.mixedTransition D.coefficientCover i j) y u)) :=
  Γ.gauge (Sum.inl i) (Sum.inr j) y hy u

def simultaneousConnection [T2Space M] [SigmaCompactSpace M] :
    PrimalAtlas (joined A D) := smoothConnection _

end ANNS.BundleConnection
