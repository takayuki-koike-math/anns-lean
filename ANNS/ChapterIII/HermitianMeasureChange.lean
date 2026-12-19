module

public import ANNS.ChapterIII.MetricDensityRatio

/-! # ANNS III.2.110. Exact change of the manifold measure for two arbitrary Hermitian metrics -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace HodgeVolume

open MeasureTheory TopologicalSpace Atlas Atlas.Pure HolBundle.Presentation
open scoped ENNReal

variable {A : Atlas X} {b : A.Pure n}
    {c : OpenPartialHomeomorph X (H m)} {d : OpenPartialHomeomorph X (H k)}
    {S T : Set X} {x : X} (g : Fundamental.Metric b)

open Bidegree.FiberHodge

variable (g' : Fundamental.Metric b)

set_option backward.defeqAttrib.useBackward true

variable [MeasurableSpace X] [BorelSpace X]

omit [TopologicalSpace X] [BorelSpace X] in
theorem map_weighted {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → X} (hf : AEMeasurable f μ) {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) :
    (μ.map f).withDensity ρ = (μ.withDensity (ρ ∘ f)).map f := by
  ext s hs
  have ht := hf.mono_ac (withDensity_absolutelyContinuous μ (ρ ∘ f))
  rw [withDensity_apply _ hs,Measure.restrict_map_of_aemeasurable hf hs,
    lintegral_map' hρ.aemeasurable (hf.restrict),Measure.map_apply_of_aemeasurable ht hs]
  exact (withDensity_apply₀ _ (hf.nullMeasurableSet_preimage hs)).symm

def weightRatio (x : X) : ℝ≥0∞ := ENNReal.ofReal (ratio g g' x)

theorem weightRatio_measurable : Measurable (weightRatio g g') :=
  (ratio_continuous g g').measurable.ennreal_ofReal

theorem patch_density (hc : A.Admits ⟨m,c⟩) :
    (patch g c).withDensity (weightRatio g g') = patch g' c := by
  have ht := c.open_target.measurableSet
  rw [patch,patch,map_weighted (c.continuousOn_symm.aemeasurable ht)
    (weightRatio_measurable g g'),weighted,weighted,restrict_withDensity ht,
    restrict_withDensity ht]
  have ha := (factor_smooth g hc).continuousOn.aemeasurable (μ := MeasureTheory.volume) ht
  have hc' : ContinuousOn (weightRatio g g' ∘ c.symm) c.target :=
    (ENNReal.continuous_ofReal.comp (ratio_continuous g g')).comp_continuousOn c.continuousOn_symm
  rw [← withDensity_mul₀ ha.ennreal_ofReal (hc'.aemeasurable ht)]
  apply congrArg (fun μ : Measure (H m) ↦ μ.map c.symm)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem ht] with z hz
  rw [Pi.mul_apply,Function.comp_apply,weightRatio,← ratio_factor g g' hc hz,
    ENNReal.ofReal_mul (ratio_pos g g' _).le,mul_comm]

variable [SigmaCompactSpace X]

theorem change_volume : dV g' = (dV g).withDensity (weightRatio g g') := by
  apply (volume_existsUnique g').unique (dV_spec g')
  intro k d hd s hs he
  rw [← patch_density g g' hd,← IsVolume.restrict_eq (g := g) (μ := dV g) (dV_spec g) hd,
    ← restrict_withDensity d.open_source.measurableSet,Measure.restrict_apply hs,
    inter_eq_self_of_subset_left he]

theorem volume_ac : (dV g').AbsolutelyContinuous (dV g) := by
  rw [change_volume g g']
  exact withDensity_absolutelyContinuous _ _

end HodgeVolume

end ANNS.ChapterIII.ComplexGeometry
