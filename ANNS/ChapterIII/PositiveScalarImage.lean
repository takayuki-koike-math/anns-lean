module

public import ANNS.ChapterIII.ScalarMeasureSpan

/-! # ANNS III.2.96. Pushing an integrable nonnegative density to a finite measure charging only the regular part -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Coefficients

open MeasureTheory Filter Set Complex
open scoped Topology Classical BoundedContinuousFunction

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] {D : Set X} {μ : Measure Y} {τ : Y → X}

theorem weighted_nn (ht : AEMeasurable τ μ) (hd : ∀ᵐ y ∂μ,τ y ∈ D)
    {f : Y → ℝ} (hf : Integrable f μ) (hp : ∀ y,0 ≤ f y) :
    weighted τ μ (fun y ↦ (f y : ℂ)) ∈ measures D := by
  let g := fun y ↦ ENNReal.ofReal (f y)
  let ν := μ.withDensity g
  have hg : AEMeasurable g μ := hf.aemeasurable.ennreal_ofReal
  have ht' : AEMeasurable τ ν := ht.mono_ac (withDensity_absolutelyContinuous μ g)
  have hn : IsFiniteMeasure ν := by
    constructor
    rw [show ν = μ.withDensity g from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hf.2
  apply Submodule.subset_span
  refine ⟨Measure.map τ ν,Measure.isFiniteMeasure_map _ _,?_,?_⟩
  · intro B hb he
    rw [Measure.map_apply_of_aemeasurable ht' hb]
    apply withDensity_absolutelyContinuous μ g
    exact measure_mono_null (show τ ⁻¹' B ⊆ {y | τ y ∉ D} from
      fun _ hy hv ↦ Set.disjoint_left.mp he hy hv) (ae_iff.mp hd)
  · intro a
    rw [integral_map ht' a.continuous.aestronglyMeasurable]
    change _ = ∫ y,a (τ y) ∂μ.withDensity g
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg
      (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with y
    simp only [g,ENNReal.toReal_ofReal (hp _),Complex.real_smul,mul_comm]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Coefficients
