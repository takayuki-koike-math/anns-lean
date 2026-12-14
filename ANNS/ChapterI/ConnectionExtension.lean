module

public import ANNS.ChapterI.ConnectionExtensionLocal

/-! # I.8.22. Transport of an arbitrary specified connection to a second atlas -/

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

theorem extended_smooth (j : (joined A D).Index) :
    ContDiffOn ℝ ∞ (extendedMatrix A D Γ j) ((C₀).chart j).target := by
  intro y hy
  let i := frameAt A D j y
  have hi : y ∈ (τ j (Sum.inl i)).source := ⟨hy,frameAt_mem A D j y⟩
  have h := (C₀).inducedMatrix_smooth j (Sum.inl i) (Γ.matrix i) hi (Γ.smooth i)
  apply ContDiffAt.contDiffWithinAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(τ j (Sum.inl i)).open_source.mem_nhds hi] with z hz
  exact extended_eq A D Γ j i hz

theorem extended_gauge (j k : (joined A D).Index) {y : E} (hy : y ∈ (τ j k).source) :
    (C₀).Relates j k y (extendedMatrix A D Γ j y) (extendedMatrix A D Γ k (τ j k y)) := by
  let i := frameAt A D j y
  have hi : y ∈ (τ j (Sum.inl i)).source := ⟨hy.1,frameAt_mem A D j y⟩
  have hki : τ j k y ∈ (τ k (Sum.inl i)).source := by
    refine ⟨((τ j k).mapsTo hy).1,?_⟩
    change ((C₀).chart k).symm (τ j k y) ∈ ((C₀).chart (Sum.inl i)).source
    rw [(C₀).mixedTransition_inverse _ _ _ hy]
    exact hi.2
  have he : τ k (Sum.inl i) (τ j k y) = τ j (Sum.inl i) y :=
    congrArg ((C₀).chart (Sum.inl i)) ((C₀).mixedTransition_inverse _ _ _ hy)
  have h := (C₀).inducedMatrix_relates j k (extendedMatrix A D Γ k) hy
  have hg := (C₀).relates_trans j k (Sum.inl i) hy hi.2 h (extended_relates A D Γ k i hki)
  rw [he] at hg
  rw [(C₀).relates_unique _ _ hi (extended_relates A D Γ j i hi) hg]
  exact h

/-- Extend a specified connection to the union with any other adapted atlas. -/
def extendConnection : PrimalAtlas (joined A D) where
  matrix := extendedMatrix A D Γ
  smooth := extended_smooth A D Γ
  gauge j k _ hy := extended_gauge A D Γ j k hy

def changeConnection : PrimalAtlas D := onRight A D (extendConnection A D Γ)

theorem changeConnection_unique (Λ : PrimalAtlas (joined A D))
    (hΛ : ∀ i y, y ∈ (A.chart i).target → Λ.matrix (Sum.inl i) y = Γ.matrix i y)
    (j : (joined A D).Index) {y : E} (hy : y ∈ ((C₀).chart j).target) :
    Λ.matrix j y = (extendConnection A D Γ).matrix j y := by
  let i := frameAt A D j y
  have hi : y ∈ (τ j (Sum.inl i)).source := ⟨hy,frameAt_mem A D j y⟩
  apply (C₀).relates_unique j (Sum.inl i) hi _ (extended_relates A D Γ j i hi)
  rw [← hΛ i _ ((τ j (Sum.inl i)).mapsTo hi).1]
  exact Λ.gauge j (Sum.inl i) y hi

end ANNS.BundleConnection
