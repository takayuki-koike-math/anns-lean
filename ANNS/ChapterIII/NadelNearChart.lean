module

public import ANNS.ChapterIII.NadelNearPartial
public import ANNS.ChapterIII.HermitianMeasureChange

/-! # ANNS III.2.134. Equality of the multiplier integrability criterion in arbitrary holomorphic coordinates -/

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

theorem Near.congr_weight {ψ : X → EReal} (h : Near μ φ f x)
    (he : φ =ᶠ[𝓝 x] ψ) : Near μ ψ f x := by
  apply h.dominate (C := 1)
  filter_upwards [he] with y hy
  simp only [density,hy,ENNReal.ofReal_one,one_mul,le_refl]

variable [SigmaCompactSpace X] {b : A.Pure k} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H n)} (hd : A.Admits ⟨n,d⟩)

include hd in
theorem volume_in_chart :
    ((dV g).restrict d.source).map d = (weighted g d).restrict d.target := by
  have he := IsVolume.restrict_eq (dV_spec g) hd
  have hm := d.continuousOn.aemeasurable (μ := dV g) d.open_source.measurableSet
  rw [he,HodgeVolume.patch] at hm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm
    (d.continuousOn_symm.aemeasurable d.open_target.measurableSet)]
  have hh : d ∘ d.symm =ᵐ[(weighted g d).restrict d.target] id := by
    filter_upwards [ae_restrict_mem d.open_target.measurableSet] with z hz
    exact d.right_inv hz
  rw [Measure.map_congr hh,Measure.map_id]

include hd in
theorem near_in_chart (hx : x ∈ d.source) :
    Near (dV g) φ f x ↔ Near volume (φ ∘ d.symm) (f ∘ d.symm) (d x) := by
  have ht := d.map_source hx
  have hc := (factor_smooth g hd).continuousOn.continuousAt (d.open_target.mem_nhds ht)
  constructor
  · intro h
    have hm := h.to_chart d hx
    rw [volume_in_chart g hd] at hm
    exact (hm.unrestrict (d.open_target.mem_nhds ht)).of_positive_density hc (factor_pos g hd ht)
  intro h
  have he : Near (weighted g d) (φ ∘ d.symm) (f ∘ d.symm) (d x) := h.local_density hc
  have hr := he.to_chart d.symm ht
  change Near (HodgeVolume.patch g d) ((φ ∘ d.symm) ∘ d) ((f ∘ d.symm) ∘ d) (d.symm (d x)) at hr
  rw [← IsVolume.restrict_eq (dV_spec g) hd,d.left_inv hx] at hr
  refine ((hr.unrestrict (d.open_source.mem_nhds hx)).congr ?_).congr_weight ?_
  · exact (d.eventually_left_inverse hx).mono fun _ hy ↦ congrArg f hy
  exact (d.eventually_left_inverse hx).mono fun _ hy ↦ congrArg φ hy

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
