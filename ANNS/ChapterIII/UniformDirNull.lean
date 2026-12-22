module

public import ANNS.ChapterIII.UniformDirClosed

/-! # ANNS III.2.176. Transport in both directions of almost-everywhere identities. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [SigmaCompactSpace X] in
theorem measurable_inv_image (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) :
    MeasurableSet ((D.c i).symm '' U) := by
  let e := D.c i
  have he : MeasurableSet (e.source.domRestrict e ⁻¹' U) :=
    (continuousOn_iff_continuous_domRestrict.mp e.continuousOn).measurable ho
  have hm := (MeasurableEmbedding.subtypeVal e.open_source.measurableSet).measurableSet_image' he
  convert hm using 1
  ext x
  rw [e.symm.image_eq_target_inter_inv_preimage hu]
  refine ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,?_⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨y.property,hy⟩

theorem chart_meas (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) :
    AEMeasurable (D.c i) (D.μ.restrict ((D.c i).symm '' U)) :=
  ((D.c i).continuousOn.mono ((D.c i).symm.mapsTo.mono_left hu).image_subset).aemeasurable
    (measurable_inv_image ho hu)

theorem map_chart (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) :
    Measure.map (D.c i) (D.μ.restrict ((D.c i).symm '' U)) = D.area i U := by
  have hm := chart_meas ho hu
  rw [restrict_symm ho hu] at hm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm (inverse_meas ho hu)]
  refine Eq.trans (Measure.map_congr (g:=id) ?_) Measure.map_id
  rw [EventuallyEq,ae_area ho hu]
  filter_upwards [ae_restrict_mem ho] with z hz
  exact (D.c i).right_inv (hu hz)

theorem ae_chart (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target)
    {P : X → Prop} (h : ∀ᵐ z ∂volume.restrict U, P ((D.c i).symm z)) :
    ∀ᵐ x ∂D.μ.restrict ((D.c i).symm '' U), P x := by
  rw [← ae_area ho hu] at h
  rw [← map_chart ho hu] at h
  filter_upwards [ae_of_ae_map (chart_meas ho hu) h,ae_restrict_mem (measurable_inv_image ho hu)]
    with x hx hg
  rwa [(D.c i).left_inv (((D.c i).symm.mapsTo.mono_left hu).image_subset hg)] at hx

end Surface

end ANNS.ChapterIII.Uniformization
