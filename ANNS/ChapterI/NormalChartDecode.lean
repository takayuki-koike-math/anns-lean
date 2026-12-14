module

public import ANNS.ChapterI.NormalJointInverse

/-! # I.8.4. Smooth reconstruction of a vector and its footpoint -/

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

omit [FiniteDimensional ℝ E] in
theorem smooth_back (a : TM) {z : E × E} (hz : z ∈ (TC a).target) :
    ContMDiffAt 𝓘(ℝ,E × E) JT ∞ (chartBack a) z := by
  rw [contMDiffAt_iff]
  refine ⟨(TC a).continuousAt_symm hz,?_⟩
  let b := chartBack a z
  have hh : z ∈ ((TC a).symm.trans (TC b)).source :=
    ⟨hz,mem_chart_source (ModelProd E E) b⟩
  have he : chartPair b ∘ chartBack a =ᶠ[𝓝 z] liftMap (overlapMap a.proj b.proj) :=
    lifted_near hh
  have hd := lift_smooth (z:=z) ((smooth_change (E:=E) a.proj b.proj).contDiffAt
    ((overlapMap a.proj b.proj).open_source.mem_nhds (metric_source hh)))
  exact (hd.congr_of_eventuallyEq he).contDiffWithinAt

def SmoothPair {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace A Z]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (d : Z → Y × TangentBundle 𝓘(ℝ,E) M) (z : Z) : Prop :=
  ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ (Prod.fst ∘ d) z ∧
  ContMDiffAt 𝓘(ℝ,A) JT ∞ (Prod.snd ∘ d) z

include hi in
omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem smooth_decode :
    ∀ᶠ z : F × E in 𝓝 (chartAt F p p,0), SmoothPair (A:=F × E) F (decode F E i p) z := by
  filter_upwards [(continuous_fst.tendsto (chartAt F p p,(0:E))).eventually (param_regular hi p)]
    with z hz
  have hc := (contMDiffOn_chart_symm (I:=JY) (x:=p) (n:=∞)).contMDiffAt
    ((chartAt F p).open_target.mem_nhds hz.1)
  have hp : ContDiffAt ℝ ∞ (fun w : F × E ↦ (paramMap E F i p w.1,w.2)) z :=
    (hz.2.2.comp z contDiffAt_fst).prodMk contDiffAt_snd
  have hd := smooth_back (zeroVector (E:=E) (i p)) (z:=(paramMap E F i p z.1,z.2))
    ((TangentBundle.mem_chart_target_iff _ _).mpr ((chartAt E (i p)).map_source hz.2.1))
  have hd' := hd.comp z hp.contMDiffAt
  have hc' := hc.comp z (contDiffAt_fst (𝕜:=ℝ) (p:=z) (n:=∞)).contMDiffAt
  exact ⟨hc',hd'⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,F) ∞ Y] in
theorem decode_center :
    decode F E i p (chartAt F p p,0)=(p,zeroVector (i p)) := by
  simp only [decode,(chartAt F p).left_inv (mem_chart_source _ _),param_center]
  have hv : (chartAt E (i p) (i p),(0:E))=chartPair (zeroVector (i p)) (zeroVector (i p)) :=
    (vector_chart (i p) 0).symm
  rw [hv]
  exact Prod.ext rfl ((TC (zeroVector (E:=E) (i p))).left_inv (mem_chart_source _ _))

include hi in
omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem decode_tendsto : Tendsto (decode F E i p) (𝓝 (chartAt F p p,0)) (𝓝 (p,zeroVector (i p))) := by
  obtain ⟨h₁,h₂⟩ := (smooth_decode hi p).self_of_nhds
  have h : ContinuousAt (decode F E i p) (chartAt F p p,0) :=
    h₁.continuousAt.prodMk h₂.continuousAt
  rw [← decode_center (F:=F)]
  exact h

end ANNS.NormalTube
