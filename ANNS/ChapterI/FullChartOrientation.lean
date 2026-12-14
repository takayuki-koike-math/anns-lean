module

public import ANNS.ChapterI.FullChartIntegral
public import ANNS.ChapterI.DiffeomorphismChart

/-! # A full smooth chart supplies its own proved orientation

The only transition of a one-chart cover is locally the identity, so its
Jacobian determinant is one. This constructs the oriented-cover data needed
by intrinsic integration directly from a full maximal-atlas chart.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.FullChart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M]
    (c : OpenPartialHomeomorph M E)

theorem self_transition_fderiv {y : E} (hy : y ∈ (c.symm.trans c).source) :
    fderiv ℝ (c.symm.trans c) y=ContinuousLinearMap.id ℝ E := by
  have he : (c.symm.trans c : E → E)=ᶠ[𝓝 y] id := by
    filter_upwards [c.open_target.mem_nhds hy.1] with z hz
    exact c.right_inv hz
  exact ((hasFDerivAt_id y).congr_of_eventuallyEq he).fderiv

theorem self_transition_det {y : E} (hy : y ∈ (c.symm.trans c).source) :
    (fderiv ℝ (c.symm.trans c) y).det=1 := by
  rw [self_transition_fderiv c hy]
  exact LinearMap.det_id

variable [ChartedSpace E M]

theorem orientedCover (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hs : c.source=univ) : OrientedAtlasIntegral.OrientedCover (fun _ : Unit ↦ c) where
  smooth _ := hc
  covers x := ⟨(),hs ▸ mem_univ x⟩
  positive _ _ y hy := by rw [self_transition_det c hy]; norm_num

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : c.source=univ)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (K : CompactExhaustion M)

def integrationCurrent : ManifoldCurrents.Current A K m :=
  ManifoldPullback.properCurrent A id contMDiff_id isProperMap_id b μ
    (fun _ : Unit ↦ c) (orientedCover c hc hs) K

theorem integrationCurrent_apply (f : ManifoldCompactDeRham.Space A K m) :
    integrationCurrent c A hc hs b μ K f=
      ∫ y,ChartCompactForms.toTest A c hc hs K f y b ∂μ :=
  ManifoldPullback.identityCurrent_eq_integral A b μ (fun _ : Unit ↦ c)
    (orientedCover c hc hs) K f () hs

theorem integrationCurrent_eq_of_cover {J : Type*} (d : J → OpenPartialHomeomorph M E)
    (O : OrientedAtlasIntegral.OrientedCover d) (j : J) (hj : d j=c) :
    integrationCurrent c A hc hs b μ K=
      ManifoldPullback.properCurrent A id contMDiff_id isProperMap_id b μ d O K := by
  subst c
  apply ContinuousLinearMap.ext
  intro f
  rw [integrationCurrent_apply,
    ManifoldPullback.identityCurrent_eq_integral A b μ d O K f j hs]

end ANNS.FullChart
