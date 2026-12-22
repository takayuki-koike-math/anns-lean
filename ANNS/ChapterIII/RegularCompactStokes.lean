module

public import ANNS.ChapterI.ProperIntegrationStokes

/-! # ANNS III.2.96. Stokes for compact pullback support along a nonproper map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

open ManifoldPullback
open ManifoldSimplexCurrents ManifoldExteriorDerivative ManifoldFormMaps BoxFormStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Model n) N]
    [IsManifold 𝓘(ℝ,Model n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,E) ∞ τ)
    {J : Type*} (c : J → OpenPartialHomeomorph N (Model n)) (O : OrientedAtlasIntegral.OrientedCover c)

include hτ in
/-- Stokes with compact support on the source. The map itself may be
nonproper. The proof uses the pullback identity from ProperIntegrationStokes. -/
theorem compact_stokes (f : SmoothForms (m := n) A) (L : Compacts N)
    (hL : ∀ x ∉ L, scalarForm A f (τ x) = 0) :
    let d := fun j => coefficient A τ (Pi.basisFun ℝ (Fin (n+1))) (c j) (smoothD A f)
    OrientedAtlasIntegral.Supported c L d ∧ OrientedAtlasIntegral.integral c volume O L d = 0 := by
  intro d
  let η : Section (E := Model n) (M := N) n :=
    sectionPullback (V := Model n) τ (scalarForm A f)
  have hη (j : J) : ContDiffOn ℝ ∞ (coordinate (c j) η) (c j).target := by
    have hs := hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (O.smooth j))
    exact (pullback_smooth A (τ ∘ (c j).symm) (scalarForm A f) (c j).open_target hs
      (coordinate_smooth A f)).congr
      (fun y hy ↦ coordinate_sectionPullback τ hτ _ (c j) (O.smooth j) hy)
  have hηL : ∀ x ∉ L, η x = 0 := by
    intro x hx
    apply ContinuousAlternatingMap.ext
    intro v
    unfold η sectionPullback
    rw [hL x hx]
    rfl
  have he (j : J) (y) (hy : y ∈ (c j).target) : d j y = derivativeCoefficients c η j y := by
    change coordinate (c j) (sectionPullback (V := Model n) τ (scalarForm A (smoothD A f))) y
      (fun i ↦ Pi.basisFun ℝ (Fin (n+1)) i)=extDeriv (coordinate (c j) η) y (frame n)
    rw [smoothD_scalarForm,coordinate_sectionPullback τ hτ _ (c j) (O.smooth j) hy]
    have heq : coordinate (c j) η =ᶠ[𝓝 y] pullback (τ ∘ (c j).symm) (scalarForm A f) := by
      filter_upwards [(c j).open_target.mem_nhds hy] with z hz
      exact coordinate_sectionPullback τ hτ _ (c j) (O.smooth j) hz
    rw [heq.extDeriv_eq,pullback_d A _ _ (c j).open_target
      (hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (O.smooth j)))
      (coordinate_smooth A f) hy]
    simp only [Pi.basisFun_apply]
    rfl
  have hs := derivativeCoefficients_supported c η L.isCompact.isClosed hηL
  refine ⟨fun j y hy hx => (he j y hy).trans (hs j y hy hx),?_⟩
  refine Eq.trans ?_ (manifold_compact_stokes c O L η hη hηL)
  apply OrientedAtlasIntegral.integral_congr_ae
  intro j
  filter_upwards [ae_restrict_mem (c j).open_target.measurableSet] with y hy
  exact he j y hy

end ANNS.ChapterIII.RegularIntegration

