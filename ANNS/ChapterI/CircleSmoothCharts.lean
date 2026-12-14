module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Tactic

/-! # Genuine smooth charts on the additive circle

The covering projection supplies topological local inverses. A continuous
lift of the identity differs locally from the identity by a constant:
local injectivity of the covering proves this directly. Consequently the
actual chart changes are smooth translations, with no manifold premise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Filter Topology
open scoped ContDiff Manifold Classical

namespace ANNS.CircleCharts

variable (T : ℝ) [Fact (0 < T)]

omit [Fact (0 < T)] in
theorem lift_eventually_translation {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContinuousOn f U) (hq : ∀ x ∈ U,(f x : AddCircle T)=(x : AddCircle T))
    {x : ℝ} (hx : x ∈ U) : f =ᶠ[𝓝 x] (fun y ↦ y+(f x-x)) := by
  obtain ⟨V,hV,hfx,hi⟩ := (AddCircle.isLocalHomeomorph_coe T).isLocallyInjective (f x)
  have h1 : ∀ᶠ y in 𝓝 x,f y ∈ V := (hf x hx).continuousAt (hU.mem_nhds hx) (hV.mem_nhds hfx)
  have h2 : ∀ᶠ y in 𝓝 x,y+(f x-x) ∈ V := by
    have hc : ContinuousAt (fun y : ℝ ↦ y+(f x-x)) x := by fun_prop
    exact hc (by simpa using hV.mem_nhds hfx)
  filter_upwards [hU.mem_nhds hx,h1,h2] with y hy hy1 hy2
  apply hi hy1 hy2
  simp only [AddCircle.coe_add,AddCircle.coe_sub,hq y hy,hq x hx,sub_self,add_zero]

omit [Fact (0 < T)] in
theorem lift_contDiffOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContinuousOn f U) (hq : ∀ x ∈ U,(f x : AddCircle T)=(x : AddCircle T)) :
    ContDiffOn ℝ ∞ f U := by
  intro x hx
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (lift_eventually_translation T hU hf hq hx)).contDiffWithinAt

def liftChart (x : ℝ) : OpenPartialHomeomorph (AddCircle T) ℝ :=
  (AddCircle.isLocalHomeomorph_coe T).localInverseAt x

def chart (x : AddCircle T) : OpenPartialHomeomorph (AddCircle T) ℝ :=
  liftChart T (AddCircle.equivIco T 0 x).val

omit [Fact (0 < T)] in
theorem liftChart_symm (x : ℝ) : (liftChart T x).symm=((↑) : ℝ → AddCircle T) :=
  (AddCircle.isLocalHomeomorph_coe T).localInverseAt_symm _

theorem chart_symm (x : AddCircle T) : (chart T x).symm=((↑) : ℝ → AddCircle T) :=
  (AddCircle.isLocalHomeomorph_coe T).localInverseAt_symm _

theorem mem_chart_source (x : AddCircle T) : x ∈ (chart T x).source := by
  have h := (AddCircle.isLocalHomeomorph_coe T).apply_self_mem_localInverseAt_source
    (x := (AddCircle.equivIco T 0 x).val)
  simpa only [chart,liftChart,AddCircle.coe_equivIco] using h

instance chartedSpace : ChartedSpace ℝ (AddCircle T) where
  atlas := range (liftChart T)
  chartAt := chart T
  mem_chart_source := mem_chart_source T
  chart_mem_atlas x := ⟨(AddCircle.equivIco T 0 x).val,rfl⟩

omit [Fact (0 < T)] in
theorem chart_change_smooth (x y : ℝ) :
    ContDiffOn ℝ ∞ ((liftChart T x).symm.trans (liftChart T y))
      ((liftChart T x).symm.trans (liftChart T y)).source := by
  let e := (liftChart T x).symm.trans (liftChart T y)
  apply lift_contDiffOn T e.open_source e.continuousOn
  intro z hz
  have hy : (liftChart T x).symm z ∈ (liftChart T y).source := hz.2
  have h := (liftChart T y).left_inv hy
  simpa only [e,OpenPartialHomeomorph.trans_apply,liftChart_symm] using h

instance isManifold : IsManifold 𝓘(ℝ) ∞ (AddCircle T) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x,rfl⟩ ⟨y,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,preimage_id,range_id,inter_univ] using chart_change_smooth T x y

theorem liftChart_mem_maximalAtlas (x : ℝ) :
    liftChart T x ∈ IsManifold.maximalAtlas 𝓘(ℝ) ∞ (AddCircle T) :=
  IsManifold.subset_maximalAtlas ⟨x,rfl⟩

theorem projection_contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ((↑) : ℝ → AddCircle T) := by
  intro x
  have h := contMDiffOn_symm_of_mem_maximalAtlas (liftChart_mem_maximalAtlas T x)
  have hx : x ∈ (liftChart T x).target :=
    (AddCircle.isLocalHomeomorph_coe T).self_mem_localInverseAt_target
  have hc := (h x hx).contMDiffAt ((liftChart T x).open_target.mem_nhds hx)
  simpa only [liftChart_symm] using hc

theorem contMDiff_iff_periodic_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : AddCircle T → F} :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,F) ∞ f ↔ ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : AddCircle T)) := by
  constructor
  · intro h
    exact (h.comp (projection_contMDiff T)).contDiff
  · intro h x
    have hx := mem_chart_source T x
    have hc := contMDiffAt_of_mem_maximalAtlas
      (liftChart_mem_maximalAtlas T (AddCircle.equivIco T 0 x).val) hx
    have hs := h.contMDiff.contMDiffAt.comp x hc
    apply hs.congr_of_eventuallyEq
    filter_upwards [(chart T x).open_source.mem_nhds hx] with y hy
    have he := (chart T x).left_inv hy
    rw [chart_symm] at he
    exact congrArg f he.symm

end ANNS.CircleCharts
