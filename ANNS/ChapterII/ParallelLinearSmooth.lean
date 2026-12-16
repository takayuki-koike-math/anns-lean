module

public import ANNS.ChapterII.ParallelLinearChart

/-! # ANNS II.3.65, II.3.73, II.3.83. Smoothness in the two adapted chart systems. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Rect.Hom

open Set Function Filter Topology CousinData CousinData.Cocycle
open scoped ContDiff Manifold
set_option synthInstance.maxSize 65536
variable {ι κ M N G H : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {c : Cocycle ι M G} {d : Cocycle κ N H} {f : N → M}
    {r s : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [DistribMulAction H (Fin s → ℂ)] [SMulCommClass H ℂ (Fin s → ℂ)]

open Bundle BundleConnection.Primal ChartTangentMaps
variable [ContinuousSMul G (Fin r → ℂ)] [ContinuousSMul H (Fin s → ℂ)]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    (W : N → (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ))
    (P : Hom c d f r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,F)
local notation "Fib" => (Fin r → ℂ)
local notation "Fout" => (Fin s → ℂ)

theorem formula_germ (hf : ContMDiff I₀ J ∞ f)
    (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p)
    (i : A.Index) (j : D.Index) {y : F}
    (hy : y ∈ (D.chart j).target) (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) :
    coordinate D (P.sectionMap hc hd α) j =ᶠ[𝓝 y]
      (fun z ↦ Rect.action F p (P.factor hc hd A D i j y).toContinuousLinearMap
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

/-- It suffices that the coefficient map be parallel on V. In particular
a local splitting need not extend as a parallel map outside V. -/
theorem raw_smoothOn {U : Opens M} {V : Opens N} (hf : ContMDiff I₀ J ∞ f)
    (h : MapsTo f V U) (α : Open.Space A U p)
    (hp : ∀ i j y, y ∈ V → f y ∈ c.U i → y ∈ d.U j →
      ∀ᶠ z in 𝓝 y, matrix c d f W i j z = matrix c d f W i j y) :
    Open.SmoothOn D V (rawSection W hc hd f α.val) := by
  intro j y hy
  obtain ⟨i,hx⟩ := A.modelCover.covers (f ((D.chart j).symm y))
  let L := (Rect.action F p (rawFactor W hc hd A D f i j y).toContinuousLinearMap).restrictScalars ℝ
  have hs := L.contDiff.contDiffAt.comp y (pulled_smooth hc hd A D hf α i j hy.1 hx (h hy.2))
  refine (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hh := hf.continuous.continuousAt.comp ((D.chart j).continuousAt_symm hy.1)
  have hw : rawFactor W hc hd A D f i j =ᶠ[𝓝 y] (fun _ ↦ rawFactor W hc hd A D f i j y) :=
    ((D.chart j).continuousAt_symm hy.1).eventually (hp _ _ _ hy.2
      (A.coefficientCover.source_subset i hx)
      (D.coefficientCover.source_subset j ((D.chart j).map_target hy.1)))
  filter_upwards [(D.chart j).open_target.mem_nhds hy.1,hh.preimage_mem_nhds
    ((A.chart i).open_source.mem_nhds hx),hw] with z h₁ h₂ h₃
  rw [raw_coord_map W hc hd A D hf α.val i j h₁ h₂,h₃]
  rfl

theorem smoothOn {U : Opens M} {V : Opens N} (hf : ContMDiff I₀ J ∞ f)
    (h : MapsTo f V U) (α : Open.Space A U p) :
    Open.SmoothOn D V (P.sectionMap hc hd α.val) :=
  raw_smoothOn P.val hc hd A D hf h α (fun i j y _ ↦ P.parallel i j y)

end ANNS.ChapterII.LocalDeRham.Rect.Hom
