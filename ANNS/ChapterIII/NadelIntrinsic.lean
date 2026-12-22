module

public import ANNS.ChapterIII.NadelModelChart

/-! # ANNS III.2.134. Intrinsic local integrability, without a pure dimension or a global metric -/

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

def LocalMass (A : Atlas X) (φ : X → EReal) (f : X → ℂ) (x : X) : Prop :=
  Near volume (φ ∘ (A.chart x).e.symm) (f ∘ (A.chart x).e.symm) ((A.chart x).e x)

def coordMetric (a : Chart X) (y : target a) : Fundamental.Metric (domain_pure (target a)) :=
  euclideanMetric ((domain (target a)).admits_chart y) (mem_subchart _ y) _

include ha in
theorem localMass_iff (hx : x ∈ a.e.source) :
    LocalMass A φ f x ↔ Near volume (φ ∘ a.e.symm) (f ∘ a.e.symm) (a.e x) := by
  let : LocallyCompactSpace (target a) := (target a).isOpen.locallyCompactSpace
  let y : target a := ⟨a.e x,a.e.map_source hx⟩
  have he : param a y = x := a.e.left_inv hx
  have hs : param a y ∈ (A.chart x).e.source := he.symm ▸ A.mem x
  have ht : param a y ∈ a.e.source := he.symm ▸ hx
  have h := (near_param_chart (φ := φ) (f := f) ha (coordMetric a y)
    (A.admits_chart x) y hs).symm.trans
    (near_param_chart ha (coordMetric a y) ha y ht)
  rw [he] at h
  exact h

theorem LocalMass.eventually (h : LocalMass A φ f x) :
    ∀ᶠ y in 𝓝 x,LocalMass A φ f y := by
  have hx := A.mem x
  have he := (localMass_iff (A.admits_chart x) hx).mp h
  filter_upwards [(A.chart x).e.open_source.eventually_mem hx,
    ((A.chart x).e.continuousAt hx).eventually he.eventually] with y hy hw
  exact (localMass_iff (A.admits_chart x) hy).mpr hw

theorem LocalMass.congr (h : LocalMass A φ f x) {w : X → ℂ} (he : f =ᶠ[𝓝 x] w) :
    LocalMass A φ w x :=
  Near.congr h (he.comp_tendsto ((A.chart x).e.tendsto_symm (A.mem x)))

section
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {k : ℕ} {b : A.Pure k} (g : Fundamental.Metric b)
theorem localMass_volume : LocalMass A φ f x ↔ Near (dV g) φ f x :=
  (near_in_chart g (A.admits_chart x) (A.mem x)).symm
end

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
