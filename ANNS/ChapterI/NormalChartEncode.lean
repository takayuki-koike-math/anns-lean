module

public import ANNS.ChapterI.NormalChartDecode

/-! # I.8.4. Recovering a normal vector from its local coordinates -/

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

def encode (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] (i : Y → M) (p : Y) (z : Y × TangentBundle 𝓘(ℝ,E) M) : F × E :=
  (chartAt F p z.1,(chartPair (zeroVector (i p)) z.2).2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y]

theorem encode_tendsto :
    Tendsto (encode F E i p) (𝓝 (p,zeroVector (E:=E) (i p))) (𝓝 (chartAt F p p,0)) := by
  let z : Y × TM := (p,zeroVector (i p))
  have hc : ContinuousAt (chartPair z.2) z.2 := (TC z.2).continuousAt (mem_chart_source _ _)
  have he : ContinuousAt (encode F E i p) z :=
    (((chartAt F p).continuousAt (mem_chart_source _ _)).comp (x:=z) (f:=Prod.fst)
      continuousAt_fst).prodMk (hc.comp (x:=z) (f:=Prod.snd) continuousAt_snd).snd
  have hu : encode F E i p z=(chartAt F p p,0) := by
    have hv : chartPair z.2 z.2=(chartAt E (i p) (i p),0) := vector_chart (i p) 0
    have hv' := congrArg Prod.snd hv
    exact Prod.ext rfl hv'
  rw [← hu]
  exact he

theorem decode_encode :
    ∀ᶠ z in 𝓝 (zeroSection g F i p), decode F E i p (encode F E i p z.val)=z.val := by
  let a := zeroVector (E:=E) (i p)
  have h₁ : Continuous (fun z : normalSet g F i ↦ z.val.1) := continuous_subtypeVal.fst
  have h₂ : Continuous (fun z : normalSet g F i ↦ z.val.2) := continuous_subtypeVal.snd
  filter_upwards [(h₁.tendsto (zeroSection g F i p)).eventually
      ((chartAt F p).open_source.mem_nhds (mem_chart_source _ _)),
    (h₂.tendsto (zeroSection g F i p)).eventually ((TC a).open_source.mem_nhds
      (mem_chart_source (ModelProd E E) a))] with z hz hw
  change z.val.1 ∈ (chartAt F p).source at hz
  have hf : paramMap E F i p (chartAt F p z.val.1)=(chartPair a z.val.2).1 := by
    change chartAt E (i p) (i ((chartAt F p).symm (chartAt F p z.val.1)))=
      chartAt E (i p) z.val.2.proj
    rw [(chartAt F p).left_inv hz,z.property.1]
  refine Prod.ext ((chartAt F p).left_inv hz) ?_
  change chartBack a (paramMap E F i p (chartAt F p z.val.1),(chartPair a z.val.2).2)=_
  rw [hf,Prod.mk.eta]
  exact (TC a).left_inv hw

theorem encode_normal_tendsto :
    Tendsto (fun z : normalSet g F i ↦ encode F E i p z.val)
      (𝓝 (zeroSection g F i p)) (𝓝 (chartAt F p p,0)) :=
  (encode_tendsto (F:=F) (E:=E) (i:=i) p).comp (continuous_subtypeVal.tendsto _)

end ANNS.NormalTube
