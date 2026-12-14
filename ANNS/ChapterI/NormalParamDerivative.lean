module

public import ANNS.ChapterI.NormalSubspace

/-! # I.8.4. The parameter derivative in actual bundle coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JY" => 𝓘(ℝ,F)
local notation "JM" => 𝓘(ℝ,E)
local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
local notation "TC" => chartAt (ModelProd E E)

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i) (p : Y)

open ChartTangentMaps IsManifold

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]

include hi in
theorem param_regular :
    ∀ᶠ x in 𝓝 (chartAt F p p), x ∈ (chartAt F p).target ∧
      i ((chartAt F p).symm x) ∈ (chartAt E (i p)).source ∧
      ContDiffAt ℝ ∞ (paramMap E F i p) x := by
  have hA := (chartAt F p).open_target.mem_nhds ((chartAt F p).map_source (mem_chart_source _ _))
  have ht : Tendsto (i ∘ (chartAt F p).symm) (𝓝 (chartAt F p p)) (𝓝 (i p)) := by
    have hu := (hi.contMDiff.continuous.continuousAt.comp
      ((chartAt F p).continuousAt_symm ((chartAt F p).map_source (mem_chart_source _ _)))).tendsto
    rwa [comp_apply,(chartAt F p).left_inv (mem_chart_source _ _)] at hu
  filter_upwards [hA,ht.eventually ((chartAt E (i p)).open_source.mem_nhds (mem_chart_source _ _)),
    param_smooth hi p] with x hx hx' hs
  exact ⟨hx,hx',hs⟩

include hi in
theorem param_derivative {x : F} (hx : x ∈ (chartAt F p).target)
    (hy : i ((chartAt F p).symm x) ∈ (chartAt E (i p)).source)
    (hs : ContDiffAt ℝ ∞ (paramMap E F i p) x) (u : F) :
    inverseTangent (chartAt E (i p)) (paramMap E F i p x) (fderiv ℝ (paramMap E F i p) x u) =
      mfderiv JY JM i ((chartAt F p).symm x) (inverseTangent (chartAt F p) x u) := by
  let c := chartAt F p
  let d := chartAt E (i p)
  have hc := (chart_mdifferentiable c (chart_mem_maximalAtlas p)).mdifferentiableAt_symm hx
  have hd := (chart_mdifferentiable d (chart_mem_maximalAtlas (i p))).mdifferentiableAt_symm
    (d.map_source hy)
  have he : d.symm ∘ paramMap E F i p =ᶠ[𝓝 x] i ∘ c.symm := by
    have ht := hi.contMDiff.continuous.continuousAt.comp (c.continuousAt_symm hx)
    filter_upwards [ht.preimage_mem_nhds (d.open_source.mem_nhds hy)] with z hz
    exact d.left_inv hz
  have hh := mfderiv_comp (f:=paramMap E F i p) x hd
    (hs.differentiableAt (by simp)).mdifferentiableAt
  rw [he.mfderiv_eq,mfderiv_comp x (hi.contMDiff.mdifferentiable (by simp) _) hc] at hh
  have hl := congrArg (fun L ↦ L u) hh.symm
  rw [mfderiv_eq_fderiv] at hl
  exact hl

include hi in
theorem param_injective : Injective (fderiv ℝ (paramMap E F i p) (chartAt F p p)) := by
  obtain ⟨hx,hy,hs⟩ := (param_regular hi p).self_of_nhds
  intro v w he
  have hh := param_derivative hi p hx hy hs v
  rw [he,param_derivative hi p hx hy hs w] at hh
  have h := hi.isImmersion.mfderiv_injective (by simp) _ hh
  exact (inverseTangentEquiv _ (chart_mem_maximalAtlas p) hx).injective h.symm

end ANNS.NormalTube
