module

public import ANNS.ChapterIII.HermitianVolumeRegularity

/-! # ANNS III.2.105. Change of variables for arbitrary measurable complex integrands on a subchart -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem integral_source (hc : A.Admits ⟨m,c⟩) {f : X → ℂ} (hf : StronglyMeasurable f) :
    ∫ y in c.source, f y ∂dV g =
    ∫ z in c.target, (factor g c z : ℂ) * f (c.symm z) ∂MeasureTheory.volume := by
  have ht := c.open_target.measurableSet
  have hm := (factor_smooth g hc).continuousOn.aemeasurable (μ := MeasureTheory.volume) ht
  rw [IsVolume.restrict_eq (dV_spec g) hc,patch,integral_map (c.continuousOn_symm.aemeasurable ht)
    hf.aestronglyMeasurable,weighted,restrict_withDensity ht,
    integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun ht
  intro z hz
  simp only [ENNReal.toReal_ofReal (factor_pos g hc hz).le,Complex.real_smul]

theorem integral_subset (hc : A.Admits ⟨m,c⟩) (hs : MeasurableSet S) (he : S ⊆ c.source)
    {f : X → ℂ} (hf : StronglyMeasurable f) :
    ∫ y in S, f y ∂dV g =
    ∫ z in c.target ∩ c.symm ⁻¹' S, (factor g c z : ℂ) * f (c.symm z) ∂MeasureTheory.volume := by
  have hm : MeasurableSet (c.target ∩ c.symm ⁻¹' S) := by
    rw [← c.image_eq_target_inter_inv_preimage he]
    exact measurable_image c hs he
  have hi := integral_source g hc (hf.indicator hs)
  rw [integral_indicator hs,Measure.restrict_restrict hs,inter_eq_self_of_subset_left he] at hi
  rw [hi,← inter_eq_self_of_subset_right (show c.target ∩ c.symm ⁻¹' S ⊆ c.target from inter_subset_left),← setIntegral_indicator hm]
  · apply setIntegral_congr_fun c.open_target.measurableSet
    intro z hz
    by_cases h : c.symm z ∈ S <;> simp [Set.indicator,h,hz]

end HodgeVolume

end ANNS.ChapterIII.ComplexGeometry
