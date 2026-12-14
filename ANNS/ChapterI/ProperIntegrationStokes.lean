module

public import ANNS.ChapterI.ProperManifoldCurrents
public import ANNS.ChapterI.ManifoldCompactStokes
public import ANNS.ChapterI.ProperCurrentDifferential

/-! # Stokes makes proper integration currents closed

For a proper smooth map from an oriented manifold without boundary, integrating
the exterior derivative of a compact test form gives zero. Compact support of
the pullback follows from properness; the already constructed atlas integral
and partition Stokes theorem give the result. This is a theorem about the
actual integration current. Boundary-atlas assembly remains separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

namespace ANNS.ManifoldPullback
open ManifoldSimplexCurrents ManifoldExteriorDerivative ManifoldFormMaps BoxFormStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Model n) N]
    [IsManifold 𝓘(ℝ,Model n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,E) ∞ τ) (hp : IsProperMap τ)
    {J : Type*} (c : J → OpenPartialHomeomorph N (Model n)) (O : OrientedAtlasIntegral.OrientedCover c)
    (K : CompactExhaustion M)

local instance instProperIntegrationStokes1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperIntegrationStokes2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperIntegrationStokes3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperIntegrationStokes4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

theorem properCurrent_stokes (f : (A.formCover (Fin n)).TestSpace K) :
    properCurrent A τ hτ hp (Pi.basisFun ℝ (Fin (n+1))) volume c O K (testDCLM A K f)=0 := by
  let S := (A.formCover (Fin n)).sectionCarrier f
  have hf := (A.formCover (Fin n)).sectionCarrier_supported f
  have hdf : (testDCLM A K f).val ∈ (A.formCover (Fin (n+1))).supported S :=
    smoothD_supported A S.isCompact.isClosed f.val hf
  rw [properCurrent_apply A τ hτ hp (Pi.basisFun ℝ (Fin (n+1))) volume c O K _ S hdf]
  let η : Section (E := Model n) (M := N) n :=
    sectionPullback (V := Model n) τ (scalarForm A f.val)
  have hη (j : J) : ContDiffOn ℝ ∞ (coordinate (c j) η) (c j).target := by
    have hs := hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (O.smooth j))
    exact (pullback_smooth A (τ ∘ (c j).symm) (scalarForm A f.val) (c j).open_target hs
      (coordinate_smooth A f.val)).congr
      (fun y hy ↦ coordinate_sectionPullback τ hτ _ (c j) (O.smooth j) hy)
  have hηS : ∀ x ∉ preimageCarrier τ hp S,η x=0 := by
    intro x hx
    have hz : (A.formCover (Fin n)).glue f.val (τ x)=0 := hf _ hx
    apply ContinuousAlternatingMap.ext
    intro v
    change ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin n)).glue f.val (τ x)) _=0
    rw [hz,map_zero]
    rfl
  calc
    _=OrientedAtlasIntegral.integral c volume O (preimageCarrier τ hp S) (derivativeCoefficients c η) := by
      apply OrientedAtlasIntegral.integral_congr_ae
      intro j
      filter_upwards [ae_restrict_mem (c j).open_target.measurableSet] with y hy
      change coordinate (c j) (sectionPullback (V := Model n) τ (scalarForm A (smoothD A f.val))) y
        (fun i ↦ Pi.basisFun ℝ (Fin (n+1)) i)=extDeriv (coordinate (c j) η) y (frame n)
      rw [smoothD_scalarForm,coordinate_sectionPullback τ hτ _ (c j) (O.smooth j) hy]
      have heq : coordinate (c j) η =ᶠ[𝓝 y] pullback (τ ∘ (c j).symm) (scalarForm A f.val) := by
        filter_upwards [(c j).open_target.mem_nhds hy] with z hz
        exact coordinate_sectionPullback τ hτ _ (c j) (O.smooth j) hz
      rw [heq.extDeriv_eq,pullback_d A _ _ (c j).open_target
        (hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (O.smooth j)))
        (coordinate_smooth A f.val) hy]
      simp only [Pi.basisFun_apply]
      rfl
    _=0 := manifold_compact_stokes c O (preimageCarrier τ hp S) η hη hηS

/-- Actual proper integration currents are closed, in every current-degree convention. -/
theorem properCurrent_closed (q : ℕ) :
    currentD A K q (properCurrent A τ hτ hp (Pi.basisFun ℝ (Fin (n+1))) volume c O K)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [currentD_apply,properCurrent_stokes A τ hτ hp c O K f,mul_zero]
  rfl

end ANNS.ManifoldPullback
