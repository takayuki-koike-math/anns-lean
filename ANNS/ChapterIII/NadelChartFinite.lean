module

public import ANNS.ChapterIII.NadelOpenFinite
public import ANNS.ChapterIII.NadelGermCompare
public import ANNS.ChapterIII.AtlasDimension

/-! # ANNS III.2.134. Transfer multiplier generators back through an arbitrary chart -/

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


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {φ : X → EReal} {f : X → ℂ} {x : X} {μ : Measure X}

open Atlas ComplexTangent HodgeVolume
variable {A : Atlas X} {B : Atlas Y} {k n : ℕ}

open ChartModel
variable [SigmaCompactSpace X] {b : A.Pure k} (g : Fundamental.Metric b)
    {a : Chart X} (ha : A.Admits a) [SigmaCompactSpace (target a)]
    (G : Fundamental.Metric (domain_pure (target a)))

include ha in
theorem near_param (y : target a) (f : X → ℂ) :
    Near (dV G) (φ ∘ param a) (f ∘ param a) y ↔ Near (dV g) φ f (param a y) := by
  have hx : param a y ∈ a.e.source := a.e.map_target y.property
  have he : a.e (param a y) = y.val := a.e.right_inv y.property
  have hd := (domain (target a)).admits_chart y
  rw [near_in_chart g ha hx,he,near_in_chart G hd ((domain (target a)).mem y)]
  change Near volume ((φ ∘ param a) ∘ (subchart (target a) y).e.symm)
    ((f ∘ param a) ∘ (subchart (target a) y).e.symm) y.val ↔ _
  have hr : param a ∘ (subchart (target a) y).e.symm =ᶠ[𝓝 y.val] a.e.symm := by
    filter_upwards [(target a).isOpen.eventually_mem y.property] with z hz
    exact congrArg (param a) (subchart_symm (target a) y ⟨z,hz⟩)
  have hu := hr.fun_comp φ
  have hv := hr.fun_comp f
  exact ⟨fun h ↦ (h.congr hv).congr_weight hu,fun h ↦ (h.congr hv.symm).congr_weight hu.symm⟩

include ha in
theorem finite_from_chart (hx : x ∈ a.e.source) (hφ : Admissible (dV g) φ)
    (hψ : Admissible (dV G) (φ ∘ param a))
    (hc : (ideal (domain (target a)) hψ).IsCoherent) : (ideal A hφ).FiniteAt x := by
  let y : target a := ⟨a.e x,a.e.map_source hx⟩
  have hmem := compare_germ (param_regular ha) hφ hψ (near_param g ha G)
  let j := Atlas.morphism (param_regular ha)
  have hj : LocallyRingedSpace.IsOpenImmersion j.val := param_open ha
  have ht := AnalyticGeometry.finite_of_open j _ _ hmem y
    ((DefiningIdeal.finite_iff _).mp hc.1 y)
  change (ideal A hφ).FiniteAt (a.e.symm (a.e x)) at ht
  rwa [a.e.left_inv hx] at ht

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
