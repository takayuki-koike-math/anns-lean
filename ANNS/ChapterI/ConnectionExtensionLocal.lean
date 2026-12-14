module

public import ANNS.ChapterI.ConnectionInduced
public import ANNS.ChapterI.BundleConnectionComparison

/-! # I.8.22. Independence of the auxiliary frame on a larger atlas -/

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

def frameAt (j : (joined A D).Index) (y : E) : A.Index :=
  (A.modelCover.covers (((C₀).chart j).symm y)).choose

omit [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem frameAt_mem (j : (joined A D).Index) (y : E) :
    ((C₀).chart j).symm y ∈ (A.chart (frameAt A D j y)).source :=
  (A.modelCover.covers _).choose_spec

def extendedMatrix (j : (joined A D).Index) (y : E) : Ω :=
  (C₀).inducedMatrix j (Sum.inl (frameAt A D j y)) (Γ.matrix (frameAt A D j y)) y

theorem extended_relates (j : (joined A D).Index) (i : A.Index) {y : E}
    (hy : y ∈ (τ j (Sum.inl i)).source) :
    (C₀).Relates j (Sum.inl i) y (extendedMatrix A D Γ j y)
      (Γ.matrix i (τ j (Sum.inl i) y)) := by
  let k := frameAt A D j y
  have hk : y ∈ (τ j (Sum.inl k)).source := ⟨hy.1,frameAt_mem A D j y⟩
  have hki : τ j (Sum.inl k) y ∈ (τ (Sum.inl k) (Sum.inl i)).source := by
    refine ⟨((τ j (Sum.inl k)).mapsTo hk).1,?_⟩
    change ((C₀).chart (Sum.inl k)).symm (τ j (Sum.inl k) y) ∈ ((C₀).chart (Sum.inl i)).source
    rw [(C₀).mixedTransition_inverse _ _ _ hk]
    exact hy.2
  have he : τ (Sum.inl k) (Sum.inl i) (τ j (Sum.inl k) y) = τ j (Sum.inl i) y :=
    congrArg ((C₀).chart (Sum.inl i)) ((C₀).mixedTransition_inverse _ _ _ hk)
  apply (C₀).relates_trans j (Sum.inl k) (Sum.inl i) hk hy.2
    ((C₀).inducedMatrix_relates j (Sum.inl k) (Γ.matrix k) hk)
  rw [← he]
  exact Γ.gauge k i _ hki

theorem extended_eq (j : (joined A D).Index) (i : A.Index) {y : E}
    (hy : y ∈ (τ j (Sum.inl i)).source) :
    extendedMatrix A D Γ j y = (C₀).inducedMatrix j (Sum.inl i) (Γ.matrix i) y :=
  (C₀).relates_unique _ _ hy (extended_relates A D Γ j i hy)
    ((C₀).inducedMatrix_relates _ _ _ hy)

theorem extended_agrees (i : A.Index) {y : E} (hy : y ∈ (A.chart i).target) :
    extendedMatrix A D Γ (Sum.inl i) y = Γ.matrix i y := by
  let k := frameAt A D (Sum.inl i) y
  have hk : y ∈ (τ (Sum.inl i) (Sum.inl k)).source := ⟨hy,frameAt_mem A D (Sum.inl i) y⟩
  exact (C₀).relates_unique _ _ hk (extended_relates A D Γ _ k hk) (Γ.gauge i k y hk)

end ANNS.BundleConnection
