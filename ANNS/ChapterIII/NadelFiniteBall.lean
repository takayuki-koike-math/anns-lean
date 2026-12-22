module

public import ANNS.ChapterIII.NadelPshBall
public import ANNS.ChapterIII.NadelChartFinite

/-! # ANNS III.2.134. Apply the intrinsic ball theorem to a chart of a larger manifold -/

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

open ChartModel Plurisubharmonic AnalyticGeometry.Exhaustion
open _root_.Metric
variable [SigmaCompactSpace X] {b : A.Pure k} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H (n+1))} (hd : A.Admits ⟨n+1,d⟩)
    {Ω : Opens (H (n+1))} {p : H (n+1)} {r R s : ℝ} {u : X → WithBot ℝ}

include hd in
theorem finite_ball_chart (hx : x ∈ d.source) (h : A.PshOn u univ)
    (hu : Psh Ω (u ∘ d.symm)) (hc : _root_.IsPreconnected (Ω : Set (H (n+1))))
    (hne : ∃ z ∈ Ω,(u ∘ d.symm) z ≠ ⊥)
    (hr : r < R) (ht : d.target ⊆ ball p r) (hR : closedBall p R ⊆ Ω)
    (hdisk : d.target = region p s) : (pshIdeal (dV g) h).FiniteAt x := by
  let a : Chart X := ⟨n+1,d⟩
  let W := target a
  let : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let y : W := ⟨d x,d.map_source hx⟩
  let e := (subchart W y).e
  have he : (domain W).Admits ⟨n+1,e⟩ := (domain W).admits_chart y
  have hs : ∀ z,z ∈ e.source := mem_subchart W y
  have h₀ : e.target = d.target := W.openPartialHomeomorphSubtypeCoe_target ⟨y⟩
  let G := euclideanMetric he hs (domain_pure W)
  have hp : (domain W).PshOn (u ∘ param a) univ :=
    h.comp (fun z _ ↦ param_regular hd z) (fun _ _ ↦ trivial)
  have hh := theorem_2_134_ball he hs G hu hc hne hr (h₀.subset.trans ht) hR
    (h₀.trans hdisk) hp (fun _ ↦ rfl)
  exact finite_from_chart g hd G hx (psh_admissible _ h) (psh_admissible _ hp) hh

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
