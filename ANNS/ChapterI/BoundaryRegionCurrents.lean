module

public import ANNS.ChapterI.RegionManifoldCurrents
public import ANNS.ChapterI.BoundaryDomainFrontier
public import ANNS.ChapterI.BoundaryDomainCoverChange
public import ANNS.ChapterI.ManifoldTestExterior
public import ANNS.ChapterI.ManifoldPullbackNaturality

/-! # Boundary currents of smooth regions and the actual Stokes formula

The continuous transpose of test differentiation is identified with the
independently defined outward face integrals. Thus continuity of the boundary
functional, its geometric support and its signed current formula are proved
without postulating Stokes. The source is a boundary-adapted region in a
boundaryless ambient manifold; an arbitrary abstract manifold with boundary
is not assumed to have such an ambient realization.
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
    {Ω : Set N} (R : BoundaryDomainCharts c Ω) (K : CompactExhaustion M)

local instance instBoundaryRegionCurrents1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instBoundaryRegionCurrents2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instBoundaryRegionCurrents3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instBoundaryRegionCurrents4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

/-- A continuous functional, identified below with the actual boundary integral. -/
def properBoundaryCurrent : StrongDual ℂ ((A.formCover (Fin n)).TestSpace K) :=
  (properRegionCurrent A τ hτ (Pi.basisFun ℝ (Fin (n+1))) volume c O R.toRegionCharts hp K).comp
    (testDCLM A K)

theorem properBoundaryCurrent_apply (f : (A.formCover (Fin n)).TestSpace K)
    (L : Compacts M) (hf : f.val ∈ (A.formCover (Fin n)).supported L) :
    properBoundaryCurrent A τ hτ hp c O R K f=
      R.boundaryIntegral O (preimageCarrier τ hp L)
        (sectionPullback (V := Model n) τ (scalarForm A f.val)) := by
  change properRegionCurrent A τ hτ (Pi.basisFun ℝ (Fin (n+1))) volume c O R.toRegionCharts hp K
    (testDCLM A K f)=_
  have hdf : (testDCLM A K f).val ∈ (A.formCover (Fin (n+1))).supported L :=
    smoothD_supported A L.isCompact.isClosed f.val hf
  rw [properRegionCurrent_apply A τ hτ (Pi.basisFun ℝ (Fin (n+1))) volume c O R.toRegionCharts hp K _ L hdf]
  let η : Section (E := Model n) (M := N) n :=
    sectionPullback (V := Model n) τ (scalarForm A f.val)
  have hη (j : J) : ContDiffOn ℝ ∞ (coordinate (c j) η) (c j).target := by
    have hs := hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (O.smooth j))
    exact (pullback_smooth A (τ ∘ (c j).symm) (scalarForm A f.val) (c j).open_target hs
      (coordinate_smooth A f.val)).congr
      (fun y hy ↦ coordinate_sectionPullback τ hτ _ (c j) (O.smooth j) hy)
  have hηL : ∀ x ∉ preimageCarrier τ hp L,η x=0 := by
    intro x hx
    have hz : (A.formCover (Fin n)).glue f.val (τ x)=0 := hf _ hx
    apply ContinuousAlternatingMap.ext
    intro v
    change ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin n)).glue f.val (τ x)) _=0
    rw [hz,map_zero]
    rfl
  calc
    _=R.toRegionCharts.integral volume O (preimageCarrier τ hp L) (derivativeCoefficients c η) := by
      apply OrientedAtlasIntegral.RegionCharts.integral_congr
      intro j y hy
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
    _=R.boundaryIntegral O (preimageCarrier τ hp L) η := R.stokes O _ η hη hηL

/-- ANNS's current-degree sign, with the boundary term identified above. -/
theorem properRegionCurrent_stokes (q : ℕ) :
    currentD A K q
      (properRegionCurrent A τ hτ (Pi.basisFun ℝ (Fin (n+1))) volume c O R.toRegionCharts hp K)=
        ((-1 : ℂ)^(q+1)) • properBoundaryCurrent A τ hτ hp c O R K := by
  apply ContinuousLinearMap.ext
  intro f
  rfl

theorem properBoundaryCurrent_vanishes_frontier (f : (A.formCover (Fin n)).TestSpace K)
    (hf : ∀ x ∈ frontier Ω,scalarForm A f.val (τ x)=0) :
    properBoundaryCurrent A τ hτ hp c O R K f=0 := by
  rw [properBoundaryCurrent_apply A τ hτ hp c O R K f
    ((A.formCover (Fin n)).sectionCarrier f) ((A.formCover (Fin n)).sectionCarrier_supported f)]
  apply R.boundaryIntegral_vanishes
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  change scalarForm A f.val (τ x) _=0
  rw [hf x hx]
  rfl

theorem properBoundaryCurrent_change_exhaustion (L : CompactExhaustion M)
    (f : (A.formCover (Fin n)).TestSpace K) :
    properBoundaryCurrent A τ hτ hp c O R L ((A.formCover (Fin n)).changeExhaustion K L f)=
      properBoundaryCurrent A τ hτ hp c O R K f := rfl

theorem properBoundaryCurrent_change_cover {J' : Type*} (d : J' → OpenPartialHomeomorph N (Model n))
    (P : OrientedAtlasIntegral.OrientedCover d) (S : BoundaryDomainCharts d Ω)
    (hpos : ∀ j k y,y ∈ ((c j).symm.trans (d k)).source →
      0 < (fderiv ℝ ((c j).symm.trans (d k)) y).det) :
    properBoundaryCurrent A τ hτ hp c O R K=properBoundaryCurrent A τ hτ hp d P S K :=
  congrArg (fun T ↦ T.comp (testDCLM A K))
    (properRegionCurrent_change_cover A τ hτ (Pi.basisFun ℝ (Fin (n+1))) volume c O R.toRegionCharts hp
      d P S.toRegionCharts K hpos)

end ANNS.ManifoldPullback
