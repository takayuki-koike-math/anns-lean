module

public import ANNS.ChapterI.ConnectionExtension

/-! # I.8.22. The original covariant derivatives are preserved by atlas change -/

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
    (Γ : PrimalAtlas A)

local notation "C₀" => SmoothBundle.AdaptedCenters.coefficientCover (joined A D)
local notation "τ" => SmoothBundle.CoordinateCover.mixedTransition (SmoothBundle.AdaptedCenters.coefficientCover (joined A D)) (SmoothBundle.AdaptedCenters.coefficientCover (joined A D))
local notation "Ω" => OneForm E (Fin r → ℂ)

variable {p : ℕ}

theorem sectionD_changeConnection (η : Primal.Section (E := E) (B := B) p)
    (ha : ∀ i, ContDiffOn ℝ ∞ (Primal.coordinate A η i) (A.chart i).target)
    (hd : ∀ i, ContDiffOn ℝ ∞ (Primal.coordinate D η i) (D.chart i).target) :
    Primal.sectionD A Γ η = Primal.sectionD D (changeConnection A D Γ) η := by
  unfold changeConnection
  rw [← sectionD_change_atlas A D _ η ha hd]
  funext x
  obtain ⟨i,hi⟩ := A.modelCover.covers x
  have hy := (A.chart i).map_source hi
  apply Primal.coordinate_injective_at A _ _ i hi
  rw [Primal.coordinate_sectionD A _ η ha i hy,Primal.coordinate_sectionD A _ η ha i hy]
  have he : (onLeft A D (extendConnection A D Γ)).matrix i (A.chart i x) =
      Γ.matrix i (A.chart i x) := extended_agrees A D Γ i hy
  simp only [Primal.localD,covariantExterior,he]

theorem dual_sectionD_changeConnection (η : Section (E := E) (B := B) p)
    (ha : ∀ i, ContDiffOn ℝ ∞ (coordinate A η i) (A.chart i).target)
    (hd : ∀ i, ContDiffOn ℝ ∞ (coordinate D η i) (D.chart i).target) :
    sectionD A (dualAtlas A Γ) η =
      sectionD D (dualAtlas D (changeConnection A D Γ)) η := by
  unfold changeConnection
  rw [← dual_sectionD_change_atlas A D _ η ha hd]
  funext x
  obtain ⟨i,hi⟩ := A.modelCover.covers x
  have hy := (A.chart i).map_source hi
  apply coordinate_injective_at A _ _ i hi
  rw [coordinate_sectionD A _ η ha i hy,coordinate_sectionD A _ η ha i hy]
  have he : (onLeft A D (extendConnection A D Γ)).matrix i (A.chart i x) =
      Γ.matrix i (A.chart i x) := extended_agrees A D Γ i hy
  simp only [localD,covariantExterior,dualAtlas,he]

end ANNS.BundleConnection
