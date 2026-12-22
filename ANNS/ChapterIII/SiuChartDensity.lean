module

public import ANNS.ChapterIII.SiuUnitSupport

/-! # ANNS III.2.103. Matching the chart density in (140) with the local Lebesgue test. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter Function
open scoped Topology Manifold ContDiff Classical ENNReal 
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.ChapterIII.Plurisubharmonic LelongNumber
open MeasureTheory WeightedIntegral
open ComplexGeometry.Multiplier ComplexGeometry.HodgeVolume
open ComplexGeometry.AnalyticGeometry
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n k : ℕ}
    {D : Opens (H n)} {u : H n → WithBot ℝ} {φ : H n → EReal}
    {c : ℝ} {x : H n}

/-- Use the chart measure comparison already proved for III.2.134.
There is no condition on the weight outside D. -/
theorem near_chart_iff [SigmaCompactSpace D]
    (g : Fundamental.Metric (Atlas.domain_pure D)) (p : D) (φ : H n → EReal) :
    Near (dV g) (φ ∘ Subtype.val) (fun _ => 1) p ↔ Near volume φ (fun _ => 1) p.val := by
  rw [near_in_chart g ((Atlas.domain D).admits_chart p) (Atlas.mem_subchart D p p)]
  have he : (φ ∘ Subtype.val) ∘ (Atlas.subchart D p).e.symm =ᶠ[𝓝 p.val] φ := by
    filter_upwards [D.isOpen.mem_nhds p.property] with z hz
    exact congrArg (φ ∘ Subtype.val) (Atlas.subchart_symm D p ⟨z,hz⟩)
  exact ⟨fun h => h.congr_weight he,fun h => h.congr_weight he.symm⟩

theorem nonintegrable_analytic (hu : Psh D u) :
    (Atlas.domain D).AnalyticSubset
      {y : D | ¬ Near volume (extended ∘ u) (fun _ => 1) y.val} := by
  let : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  by_cases h : Nonempty D
  · let p := h.some
    let e := (Atlas.subchart D p).e
    have he : (Atlas.domain D).Admits ⟨n,e⟩ := (Atlas.domain D).admits_chart p
    let G := euclideanMetric he (Atlas.mem_subchart D p) (Atlas.domain_pure D)
    have hs := psh_support G (domain_psh hu)
    have hi : (fun y : D => ¬ Near (dV G) (extended ∘ (u ∘ Subtype.val)) (fun _ => 1) y) =
        (fun y : D => ¬ Near volume (extended ∘ u) (fun _ => 1) y.val) :=
      funext fun y => propext (not_congr (near_chart_iff G y (extended ∘ u)))
    rw [← hi]
    exact hs
  exact fun y => (h ⟨y⟩).elim

end ANNS.ChapterIII.SiuLevels

