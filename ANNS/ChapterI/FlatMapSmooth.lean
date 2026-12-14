module

public import ANNS.ChapterI.FlatMapFormula

/-! # I.8.42. Smoothness on arbitrary opens for the actual pullback. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {ι κ M N G : Type*} [TopologicalSpace M] [TopologicalSpace N] [Group G] [TopologicalSpace G]
    {c : Cocycle ι M G} {d : Cocycle κ N G} {f : N → M}

open Bundle BundleConnection.Primal CousinData.Cocycle ChartTangentMaps
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (P : Along c d f) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,F)
local notation "Fib" => (Fin r → ℂ)

namespace Along


theorem formula_germ (hf : ContMDiff I₀ J ∞ f)
    (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p)
    (i : A.Index) (j : D.Index) {y : F}
    (hy : y ∈ (D.chart j).target) (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) :
    coordinate D (P.sectionMap hc hd α) j =ᶠ[𝓝 y]
      (fun z ↦ ConnectionForms.coefficientAction F Fib p (actionCLE (F:=Fib)
        (P.factor hc hd A D i j y)).toContinuousLinearMap
        (FormPullback.pullback (mapChart hc hd A D f i j) (coordinate A α i) z)) := by
  have hh := hf.continuous.continuousAt.comp ((D.chart j).continuousAt_symm hy)
  filter_upwards [(D.chart j).open_target.mem_nhds hy,hh.preimage_mem_nhds
    ((A.chart i).open_source.mem_nhds hx),P.factor_constant hc hd A D i j hy hx] with z h₁ h₂ h₃
  rw [P.coord_map hc hd A D hf α i j h₁ h₂,h₃]

theorem map_chart_smooth (hf : ContMDiff I₀ J ∞ f) (i : A.Index) (j : D.Index)
    {y : F} (hy : y ∈ (D.chart j).target) (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) :
    ContDiffAt ℝ ∞ (mapChart hc hd A D f i j) y := by
  have hs := (contMDiffAt_of_mem_maximalAtlas (A.modelCover.chart_smooth i) hx).comp y
    ((hf _).comp y (contMDiffAt_symm_of_mem_maximalAtlas (D.modelCover.chart_smooth j) hy))
  exact hs.contDiffAt

theorem pulled_smooth {U : Opens M} (hf : ContMDiff I₀ J ∞ f) (α : Open.Space A U p)
    (i : A.Index) (j : D.Index) {y : F} (hy : y ∈ (D.chart j).target)
    (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) (hu : f ((D.chart j).symm y) ∈ U) :
    ContDiffAt ℝ ∞ (FormPullback.pullback (mapChart hc hd A D f i j) (coordinate A α.val i)) y := by
  have h := map_chart_smooth hc hd A D hf i j hy hx
  have hm : mapChart hc hd A D f i j y ∈ Open.domain A U i := by
    refine ⟨(A.chart i).map_source hx,?_⟩
    change (A.chart i).symm ((A.chart i) (f ((D.chart j).symm y))) ∈ U
    rwa [(A.chart i).left_inv hx]
  have ha := (α.property.1 i).contDiffAt ((Open.domain A U i).isOpen.mem_nhds hm)
  exact ((FormPullback.compContinuousLinearMap_smooth (E:=E) (E':=F) (F:=Fib)
    (p:=p)).contDiffAt.comp y (h.fderiv_right (by simp))).clm_apply (ha.comp y h)

theorem smoothOn {U : Opens M} {V : Opens N} (hf : ContMDiff I₀ J ∞ f)
    (h : MapsTo f V U) (α : Open.Space A U p) :
    Open.SmoothOn D V (P.sectionMap hc hd α.val) := by
  intro j y hy
  obtain ⟨i,hx⟩ := A.modelCover.covers (f ((D.chart j).symm y))
  let L := (ConnectionForms.coefficientAction F Fib p (actionCLE (F:=Fib)
    (P.factor hc hd A D i j y)).toContinuousLinearMap).restrictScalars ℝ
  have hs := L.contDiff.contDiffAt.comp y (pulled_smooth hc hd A D hf α i j hy.1 hx (h hy.2))
  exact (hs.congr_of_eventuallyEq (P.formula_germ hc hd A D hf α.val i j hy.1 hx)).contDiffWithinAt

end Along

end ANNS.FlatMaps
