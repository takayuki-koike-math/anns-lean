module

public import ANNS.ChapterIII.NadelNearChart
public import ANNS.ChapterIII.NadelEuclideanMetric
public import ANNS.ChapterIII.AtlasDimension
public import ANNS.ChapterIII.PullbackChart

/-! # ANNS III.2.134. One metric on a model chart compares all coordinate tests, even in variable dimension -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier


open Atlas ComplexTangent HodgeVolume ChartModel
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {a c : Chart X}
    (ha : A.Admits a) {x : X} {φ ψ : X → EReal} {f : X → ℂ}

def paramMap (a : Chart X) (y : target a) : OpenPartialHomeomorph (target a) X :=
  (subchart (target a) y).e.trans a.e.symm

theorem param_source (a : Chart X) (y z : target a) : z ∈ (paramMap a y).source :=
  ⟨mem_subchart _ y z,z.property⟩

include ha in
theorem param_inverse (y : target a) (x : X) (hx : x ∈ (paramMap a y).target) :
    A.RegularAt (domain (target a)) (paramMap a y).symm x := by
  apply domain_target_iff.mpr
  refine (good_chart ha hx.1).congr ?_
  filter_upwards [(paramMap a y).open_target.eventually_mem hx] with z hz
  exact ((subchart (target a) y).e.right_inv hz.2).symm

include ha in
theorem param_chart (hc : A.Admits c) (y : target a) :
    (domain (target a)).Admits ⟨c.dim,(paramMap a y).trans c.e⟩ :=
  pull_chart (paramMap a y) (fun z _ ↦ param_regular ha z) (param_inverse ha y) hc

variable [SigmaCompactSpace (target a)] (G : Fundamental.Metric (domain_pure (target a)))

include ha in
theorem near_param_chart (hc : A.Admits c) (y : target a) (hx : param a y ∈ c.e.source) :
    Near (dV G) (φ ∘ param a) (f ∘ param a) y ↔
      Near volume (φ ∘ c.e.symm) (f ∘ c.e.symm) (c.e (param a y)) := by
  let e := paramMap a y
  have hs : y ∈ (e.trans c.e).source := ⟨param_source a y y,hx⟩
  rw [near_in_chart G (param_chart ha hc y) hs]
  have ht : param a ∘ (e.trans c.e).symm =ᶠ[𝓝 (c.e (param a y))] c.e.symm := by
    filter_upwards [(e.trans c.e).open_target.eventually_mem ((e.trans c.e).map_source hs)]
      with z hz
    exact e.right_inv hz.2
  have hu := ht.fun_comp φ
  have hv := ht.fun_comp f
  exact ⟨fun h ↦ (h.congr hv).congr_weight hu,fun h ↦ (h.congr hv.symm).congr_weight hu.symm⟩

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
