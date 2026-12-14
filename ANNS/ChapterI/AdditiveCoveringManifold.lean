module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Tactic

/-! # Smooth manifold structure from an additive covering of a real vector space

Surjective additive local homeomorphisms admit smooth quotient charts:
their transitions are locally translations. This supplies the coordinate
model needed for circles and real tori, without assuming smoothness of a
quotient manifold or of the projection.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped ContDiff Manifold Classical

namespace ANNS

structure AdditiveCovering (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup M] [TopologicalSpace M] where
  projection : E →+ M
  local_homeomorph : IsLocalHomeomorph projection
  surjective : Surjective projection

namespace AdditiveCovering

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup M] [TopologicalSpace M] (C : AdditiveCovering E M)

theorem lift_eventually_translation {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContinuousOn f U) (hq : ∀ x ∈ U,C.projection (f x)=C.projection x)
    {x : E} (hx : x ∈ U) : f =ᶠ[𝓝 x] (fun y ↦ y+(f x-x)) := by
  obtain ⟨V,hV,hfx,hi⟩ := C.local_homeomorph.isLocallyInjective (f x)
  have h1 : ∀ᶠ y in 𝓝 x,f y ∈ V := (hf x hx).continuousAt (hU.mem_nhds hx) (hV.mem_nhds hfx)
  have h2 : ∀ᶠ y in 𝓝 x,y+(f x-x) ∈ V := by
    have hc : ContinuousAt (fun y : E ↦ y+(f x-x)) x := by fun_prop
    exact hc (by simpa using hV.mem_nhds hfx)
  filter_upwards [hU.mem_nhds hx,h1,h2] with y hy hy1 hy2
  apply hi hy1 hy2
  rw [map_add,map_sub,hq y hy,hq x hx,sub_self,add_zero]

theorem lift_contDiffOn {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContinuousOn f U) (hq : ∀ x ∈ U,C.projection (f x)=C.projection x) :
    ContDiffOn ℝ ∞ f U := by
  intro x hx
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (C.lift_eventually_translation hU hf hq hx)).contDiffWithinAt

def liftChart (x : E) : OpenPartialHomeomorph M E := C.local_homeomorph.localInverseAt x

theorem liftChart_symm (x : E) : ⇑(C.liftChart x).symm=⇑C.projection :=
  C.local_homeomorph.localInverseAt_symm _

def representative (x : M) : E := (C.surjective x).choose

theorem projection_representative (x : M) : C.projection (C.representative x)=x := (C.surjective x).choose_spec

def chart (x : M) : OpenPartialHomeomorph M E := C.liftChart (C.representative x)

theorem mem_chart_source (x : M) : x ∈ (C.chart x).source := by
  have h := C.local_homeomorph.apply_self_mem_localInverseAt_source (x := C.representative x)
  rwa [C.projection_representative x] at h

@[instance_reducible] def chartedSpace : ChartedSpace E M where
  atlas := range C.liftChart
  chartAt := C.chart
  mem_chart_source := C.mem_chart_source
  chart_mem_atlas x := ⟨C.representative x,rfl⟩

theorem chart_change_smooth (x y : E) :
    ContDiffOn ℝ ∞ ((C.liftChart x).symm.trans (C.liftChart y))
      ((C.liftChart x).symm.trans (C.liftChart y)).source := by
  let e := (C.liftChart x).symm.trans (C.liftChart y)
  apply C.lift_contDiffOn e.open_source e.continuousOn
  intro z hz
  have hy : (C.liftChart x).symm z ∈ (C.liftChart y).source := hz.2
  have h := (C.liftChart y).left_inv hy
  simpa only [e,OpenPartialHomeomorph.trans_apply,C.liftChart_symm] using h

theorem isManifold : letI := C.chartedSpace; IsManifold 𝓘(ℝ,E) ∞ M := by
  let := C.chartedSpace
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x,rfl⟩ ⟨y,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,preimage_id,range_id,inter_univ] using C.chart_change_smooth x y

theorem liftChart_mem_maximalAtlas (x : E) :
    letI := C.chartedSpace
    C.liftChart x ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := by
  let := C.chartedSpace
  let := C.isManifold
  exact IsManifold.subset_maximalAtlas ⟨x,rfl⟩

theorem projection_contMDiff : letI := C.chartedSpace
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.projection := by
  let := C.chartedSpace
  let := C.isManifold
  intro x
  have hx : x ∈ (C.liftChart x).target := C.local_homeomorph.self_mem_localInverseAt_target
  have hc := contMDiffAt_symm_of_mem_maximalAtlas (C.liftChart_mem_maximalAtlas x) hx
  simpa only [C.liftChart_symm] using hc

theorem contMDiff_iff_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} :
    letI := C.chartedSpace
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ↔ ContDiff ℝ ∞ (f ∘ C.projection) := by
  let := C.chartedSpace
  let := C.isManifold
  constructor
  · intro h
    exact (h.comp C.projection_contMDiff).contDiff
  · intro h x
    have hx := C.mem_chart_source x
    have hc := contMDiffAt_of_mem_maximalAtlas (C.liftChart_mem_maximalAtlas (C.representative x)) hx
    have hs := h.contMDiff.contMDiffAt.comp x hc
    apply hs.congr_of_eventuallyEq
    filter_upwards [(C.chart x).open_source.mem_nhds hx] with y hy
    have he := (C.chart x).left_inv hy
    rw [show ⇑(C.chart x).symm=⇑C.projection from C.liftChart_symm _] at he
    exact congrArg f he.symm

end AdditiveCovering
end ANNS
