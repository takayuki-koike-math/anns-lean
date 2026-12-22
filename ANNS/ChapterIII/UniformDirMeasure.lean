module

public import ANNS.ChapterIII.UniformDirDensity

/-! # ANNS III.2.176. Change of measure to scalar charts, including null sets. -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]


def area (D : Surface A) (i : X) (U : Set ℂ) : Measure ℂ :=
  (MeasureTheory.volume.restrict U).withDensity fun z => ENNReal.ofReal (D.ρ i z)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem density_meas (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) :
    AEMeasurable (D.ρ i) (MeasureTheory.volume.restrict U) :=
  ((D.smooth i).continuousOn.mono hu).aemeasurable ho

omit [SigmaCompactSpace X] in
theorem inverse_meas (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) :
    AEMeasurable (D.c i).symm (D.area i U) :=
  (((D.c i).continuousOn_symm.mono hu).aemeasurable ho).mono_ac (withDensity_absolutelyContinuous _ _)

theorem restrict_symm (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) :
    D.μ.restrict ((D.c i).symm '' U) = (D.area i U).map (D.c i).symm := by
  let e := D.c i
  ext S hS
  have he : S ∩ e.symm '' U = e.symm '' (e.symm ⁻¹' S ∩ U) := by
    rw [image_preimage_inter]
  have hm : MeasurableSet (e.symm ⁻¹' S ∩ U) := by
    have ht : MeasurableSet (U.domRestrict e.symm ⁻¹' S) :=
      (continuousOn_iff_continuous_domRestrict.mp (e.continuousOn_symm.mono hu)).measurable hS
    convert (MeasurableEmbedding.subtypeVal ho).measurableSet_image' ht using 1
    ext z
    refine ⟨fun h => ⟨⟨z,h.2⟩,h.1,rfl⟩,?_⟩
    rintro ⟨w,h,rfl⟩
    exact ⟨h,w.property⟩
  rw [Measure.restrict_apply hS,he,volume_image hm (inter_subset_right.trans hu),
    Measure.map_apply_of_aemeasurable (inverse_meas ho hu) hS,area,withDensity_apply',
    Measure.restrict_restrict' ho]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem ae_area (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) :
    ae (D.area i U) = ae (MeasureTheory.volume.restrict U) := by
  apply le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
  intro s hs
  filter_upwards [(ae_withDensity_iff' (density_meas ho hu).ennreal_ofReal).mp hs,
    ae_restrict_mem ho] with z h hz
  exact h (ENNReal.ofReal_pos.mpr (pos (hu hz))).ne'

end Surface

end ANNS.ChapterIII.Uniformization
