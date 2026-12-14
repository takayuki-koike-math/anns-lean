module

public import ANNS.ChapterI.NormalChartEncode

/-! # I.8.4. The simultaneous equations recover the actual normal exponential -/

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

include hi in
omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem constraint_near :
    ∀ᶠ z : F × E in 𝓝 (chartAt F p p,0),
      decode F E i p z ∈ normalSet g F i ↔ constraint g F i p z.1 z.2=0 := by
  filter_upwards [(continuous_fst.tendsto (chartAt F p p,(0:E))).eventually (param_regular hi p)]
    with z hz
  exact constraint_iff g hi p hz.1 hz.2.1 hz.2.2 z.2

variable [T2Space M]

include hi in
omit [FiniteDimensional ℝ F] in
theorem decode_exp :
    ∀ᶠ z : F × E in 𝓝 (chartAt F p p,0),
      exponential g (decode F E i p z).2=(chartAt E (i p)).symm (joint g F i p z).2 ∧
      (joint g F i p z).2 ∈ (chartAt E (i p)).target := by
  let a := zeroVector (E:=E) (i p)
  let c := normal g (i p)
  have hm : a ∈ patch g (i p) := vertical_mem g (i p) _ (zero_mem g (i p))
  filter_upwards [((continuous_snd.tendsto _).comp (decode_tendsto hi p)).eventually ((patch_open g (i p)).mem_nhds hm),
    (continuous_fst.tendsto (chartAt F p p,(0:E))).eventually (param_regular hi p)] with z hz hv
  have h₁ : (paramMap E F i p z.1,z.2) ∈ (TC a).target :=
    (TangentBundle.mem_chart_target_iff _ _).mpr ((chartAt E (i p)).map_source hv.2.1)
  have he : chartPair a (decode F E i p z).2=(paramMap E F i p z.1,z.2) :=
    (TC a).right_inv h₁
  change (decode F E i p z).2 ∈ patch g (i p) at hz
  have h₂ : chartPair a (decode F E i p z).2 ∈ c.family.base := hz.2
  rw [he] at h₂
  refine ⟨?_,c.family.target h₂⟩
  exact (exp_on_patch g (i p) hz).trans (congrArg (fun w ↦ (chartAt E (i p)).symm
    (c.family.endPoint w)) he)

include hi in
omit [FiniteDimensional ℝ F] in
theorem joint_normal :
    ∀ᶠ z in 𝓝 (zeroSection g F i p),
      joint g F i p (encode F E i p z.val)=(0,chartAt E (i p) (onNormal g F i z)) := by
  have ht := encode_normal_tendsto g (i:=i) (F:=F) p
  filter_upwards [ht.eventually (constraint_near g hi p),ht.eventually (decode_exp g hi p),
    decode_encode g (F:=F) (i:=i) p] with z hc he hd
  rw [hd] at hc he
  exact Prod.ext (hc.mp z.property) ((congrArg (chartAt E (i p)) he.1).trans
    ((chartAt E (i p)).right_inv he.2)).symm

end ANNS.NormalTube
