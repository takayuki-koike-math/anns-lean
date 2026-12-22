module

public import ANNS.ChapterIII.ComplexScalarImage

/-! # ANNS III.2.96. A countable sum in the span of finite Borel measures. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction
variable {ι X Y : Type} [Countable ι]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    {D : Set X} {τ : ι → Y → X} {μ : ι → Measure Y} {F : ι → Y → ℂ}

/-- An absolutely integrable family of complex densities defines an element
of the span of ordinary finite measures. Use a single measure on the disjoint
union, so no topological closure of that span is needed. -/
theorem weighted_series (ht : ∀ i, AEMeasurable (τ i) (μ i))
    (hd : ∀ i y, τ i y ∈ D) (hf : ∀ i, Integrable (F i) (μ i))
    (hs : Summable (fun i => ∫ y, ‖F i y‖ ∂μ i)) :
    (fun a : X →ᵇ ℂ => ∑' i, Coefficients.weighted (τ i) (μ i) (F i) a) ∈
      Coefficients.measures D := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let e (i : ι) (y : Y) := (i,y)
  have he (i : ι) : MeasurableEmbedding (e i) :=
    MeasurableEmbedding.prodMk_left i MeasurableEmbedding.id
  let ν := fun i => Measure.map (e i) (μ i)
  let g := Function.uncurry F
  let t := Function.uncurry τ
  have hg : Integrable g (Measure.sum ν) := by
    refine integrable_sum_measure ?_ ?_
    · exact fun i => (he i).integrable_map_iff.mpr (hf i)
    have hEq : (fun i => ∫ x, ‖g x‖ ∂ν i) = fun i => ∫ y, ‖F i y‖ ∂μ i :=
      funext fun i => (he i).integral_map _
    rwa [hEq]
  have hm : AEMeasurable t (Measure.sum ν) :=
    aemeasurable_sum_measure_iff.mpr fun i => (he i).aemeasurable_map_iff.mpr (ht i)
  have hw := Coefficients.weighted_complex hm (ae_of_all _ (fun x => hd x.1 x.2)) hg
  refine Eq.mp (congrArg (fun w => w ∈ Coefficients.measures D) ?_) hw
  funext a
  unfold Coefficients.weighted
  rw [integral_sum_measure (Coefficients.product_integrable hm hg a)]
  exact tsum_congr fun i => (he i).integral_map _

end ANNS.ChapterIII.RegularIntegration

