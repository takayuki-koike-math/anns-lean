module

public import ANNS.ChapterI.NativeExponential

/-! # I.8.3–6. Smoothness on the entire open domain and genuine tangent-space normal neighborhoods -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalGeometry

open Bundle IsManifold
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "MI" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle MI M
local notation "TI" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TC" => chartAt (ModelProd E E)


variable [FiniteDimensional ℝ E] (g : NativeMetric E M) (p : M)
    {z : TangentBundle 𝓘(ℝ,E) M}

omit [FiniteDimensional ℝ E] in
theorem chart_pair_smooth (a : TM) :
    ContMDiffOn TI 𝓘(ℝ,E × E) ∞ (chartPair a) (TC a).source := by
  intro b hb
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  refine ⟨(TC a).continuousAt hb,?_⟩
  have hs := smooth_change (E:=E) b.proj a.proj
  have hh : TC b b ∈ ((TC b).symm.trans (TC a)).source :=
    ⟨(TC b).map_source (mem_chart_source _ _),by
      change (TC b).symm (TC b b) ∈ (TC a).source
      rwa [(TC b).left_inv (mem_chart_source _ _)]⟩
  have he : chartPair a ∘ chartBack b =ᶠ[𝓝 (chartPair b b)]
      liftMap (overlapMap b.proj a.proj) := lifted_near hh
  have hd := lift_smooth (z:=chartPair b b) (hs.contDiffAt
    ((overlapMap b.proj a.proj).open_source.mem_nhds (metric_source hh)))
  exact (hd.congr_of_eventuallyEq he).contDiffWithinAt

variable [T2Space M]

theorem exponential_smooth : ContMDiffOn TI MI ∞ (exponential g) (expDomain g) := by
  intro z hz
  obtain ⟨a,ha⟩ := mem_iUnion.mp hz
  let F := (normal g a).family
  have hc := F.endPoint_smooth.contMDiffOn.comp
    ((chart_pair_smooth (zeroVector (E:=E) a)).mono
      (show patch g a ⊆ _ from fun _ hu ↦ hu.1)) (fun _ hu ↦ hu.2)
  have hd := (contMDiffOn_chart_symm (I:=MI) (x:=a)).comp hc
    (fun _ hu ↦ F.target hu.2)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hd.contMDiffAt ((patch_open g a).mem_nhds ha)).congr_of_eventuallyEq
  filter_upwards [(patch_open g a).mem_nhds ha] with v hv
  exact exp_on_patch g a hv

/-- The domain is identified with the tangent space using its preferred chart at the center. -/
def normalMap : OpenPartialHomeomorph (TangentSpace MI p) M := by exact expChart (E:=E) g p

theorem normal_neighborhood :
    0 ∈ (normalMap g p).source ∧ p ∈ (normalMap g p).target ∧
    (∀ v ∈ (normalMap g p).source, (⟨p,v⟩ : TM) ∈ expDomain g ∧
      normalMap g p v=exponential g (⟨p,v⟩ : TM)) ∧
    ContMDiffOn MI MI ∞ (expChart g p) (expChart g p).source ∧
    ContMDiffOn MI MI ∞ (expChart g p).symm (expChart g p).target :=
  ⟨zero_mem g p,center_mem g p,fun v hv ↦ ⟨mem_iUnion.mpr ⟨p,vertical_mem g p v hv⟩,
    (exp_vertical g p hv).symm⟩,exp_smooth g p,exp_inverse_smooth g p⟩

end ANNS.NormalGeometry
