module

public import ANNS.ChapterI.JoinedBundleConnection

/-! # I.8.22. Comparison of actual primal and dual exterior derivatives -/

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
    (Γ : PrimalAtlas (joined A D)) {p : ℕ}

/-- The derivatives obtained by working in either cover coincide as actual
sections on M, in every exterior degree. -/
theorem sectionD_change_atlas (η : Primal.Section (E := E) (B := B) p)
    (ha : ∀ i, ContDiffOn ℝ ∞ (Primal.coordinate A η i) (A.chart i).target)
    (hd : ∀ i, ContDiffOn ℝ ∞ (Primal.coordinate D η i) (D.chart i).target) :
    Primal.sectionD A (onLeft A D Γ) η = Primal.sectionD D (onRight A D Γ) η := by
  have h : ∀ i, ContDiffOn ℝ ∞ (Primal.coordinate (joined A D) η i)
      ((joined A D).chart i).target := by
    rintro (i|j)
    · exact ha i
    · exact hd j
  funext x
  obtain ⟨i,hi⟩ := A.modelCover.covers x
  obtain ⟨j,hj⟩ := D.modelCover.covers x
  rw [Primal.sectionD_eq_local A _ η ha i hi,Primal.sectionD_eq_local D _ η hd j hj]
  exact Primal.localD_reconstruction_eq (joined A D) Γ η h (Sum.inl i) (Sum.inr j) hi hj

/-- The dual derivative has the same independence, for the dual of the
given primal connection on the common atlas. -/
theorem dual_sectionD_change_atlas (η : Section (E := E) (B := B) p)
    (ha : ∀ i, ContDiffOn ℝ ∞ (coordinate A η i) (A.chart i).target)
    (hd : ∀ i, ContDiffOn ℝ ∞ (coordinate D η i) (D.chart i).target) :
    sectionD A (dualAtlas A (onLeft A D Γ)) η = sectionD D (dualAtlas D (onRight A D Γ)) η := by
  have h : ∀ i, ContDiffOn ℝ ∞ (coordinate (joined A D) η i)
      ((joined A D).chart i).target := by
    rintro (i|j)
    · exact ha i
    · exact hd j
  funext x
  obtain ⟨i,hi⟩ := A.modelCover.covers x
  obtain ⟨j,hj⟩ := D.modelCover.covers x
  rw [sectionD_eq_local A _ η ha i hi,sectionD_eq_local D _ η hd j hj]
  exact localD_reconstruction_eq (joined A D) (dualAtlas _ Γ) η h (Sum.inl i) (Sum.inr j) hi hj

end ANNS.BundleConnection
