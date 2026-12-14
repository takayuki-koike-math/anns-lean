module

public import ANNS.ChapterI.FlatPrimalGaugeForms

/-! # Primal coordinate comparison with the actual global flat gauge -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {p : ℕ}

theorem primalCoordinate_eq_flatPrimalCoordinate
    (η : BundleConnection.Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    BundleConnection.Primal.coordinate A η j y=
      ConnectionForms.coefficientAction E (Fin r → ℂ) p
        (actionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)⁻¹).toContinuousLinearMap
        (c.flatPrimalCoordinate hc (A.chart j) η y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h := c.nativeFlatEquiv_coordinate hc (c.cover (A.point j)).choose
    (A.coefficientCover.source_subset j ((A.chart j).map_target hy))
    (c.nativeFlatEquiv hc ((A.chart j).symm y)
      (η ((A.chart j).symm y) (ChartTangentMaps.inverseTangent (A.chart j) y ∘ v)))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

theorem flatPrimalCoordinate_eq_primalCoordinate
    (η : BundleConnection.Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    c.flatPrimalCoordinate hc (A.chart j) η y=
      ConnectionForms.coefficientAction E (Fin r → ℂ) p
        (actionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)).toContinuousLinearMap
        (BundleConnection.Primal.coordinate A η j y) := by
  rw [c.primalCoordinate_eq_flatPrimalCoordinate hc A η j hy]
  apply ContinuousAlternatingMap.ext
  intro v
  change _=c.flatGaugeChart hc A j y • ((c.flatGaugeChart hc A j y)⁻¹ •
    (c.flatPrimalCoordinate hc (A.chart j) η y v))
  rw [smul_inv_smul]

theorem flatPrimalCoordinate_local_smooth (f : BundleConnection.Primal.Forms A p) (j : A.Index) :
    ContDiffOn ℝ ∞ (c.flatPrimalCoordinate hc (A.chart j) f.val)
      (A.chart j).target := by
  intro y hy
  let L := (ConnectionForms.coefficientAction E (Fin r → ℂ) p
    (actionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)).toContinuousLinearMap).restrictScalars ℝ
  have he : c.flatPrimalCoordinate hc (A.chart j) f.val =ᶠ[𝓝 y]
      (fun z ↦ L (BundleConnection.Primal.coordinate A f.val j z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy,c.flatGaugeChart_eventually hc A j hy] with z hz hg
    rw [c.flatPrimalCoordinate_eq_primalCoordinate hc A _ j hz,hg]
    rfl
  exact ((L.contDiff.contDiffAt.comp y ((f.property j).contDiffAt
    ((A.chart j).open_target.mem_nhds hy))).congr_of_eventuallyEq he).contDiffWithinAt

end ANNS.CousinData.Cocycle
