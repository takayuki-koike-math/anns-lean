import ANNS.ChapterI.CoordinateAEEquiv
import ANNS.ChapterI.LocallyLpGluing
import ANNS.ChapterI.HermitianLocalLp

/-! Concrete coordinate translation and gluing of local a.e. classes. -/

noncomputable section
open Set Function MeasureTheory Topology Bundle
open scoped ENNReal ContDiff

namespace LocalChartsExample

def translation : OpenPartialHomeomorph ℝ ℝ := (Homeomorph.addRight (3 : ℝ)).toOpenPartialHomeomorph

theorem translation_smooth : ContDiffOn ℝ 1 translation translation.source :=
  (contDiff_id.add contDiff_const).contDiffOn

theorem translation_inverse_smooth : ContDiffOn ℝ 1 translation.symm translation.target :=
  (contDiff_id.sub contDiff_const).contDiffOn

-- No change-of-variables premise is supplied for this actual coordinate translation.
example (f : ℝ → ℂ) (p : ℝ≥0∞) :
    ANNS.LocalLp.On (fun x ↦ f (x+3)) p volume univ ↔ ANNS.LocalLp.On f p volume univ :=
  ANNS.CoordinateMeasureChange.localLp_comp_iff volume translation
    translation_smooth translation_inverse_smooth

-- The same translation acts on actual a.e. equivalence classes, for every p.
def translatedLp (p : ℝ≥0∞) :
    ANNS.LocalLp.classes p (volume : Measure ℝ) univ ≃ₗ[ℂ]
      ANNS.LocalLp.classes p (volume : Measure ℝ) univ :=
  ANNS.CoordinateMeasureChange.pullbackLpEquiv volume translation
    translation_smooth translation_inverse_smooth p

def domains : Bool → Set ℝ | false => Iio 1 | true => Ioi (-1)

theorem domains_open (i : Bool) : IsOpen (domains i) := by
  cases i
  · exact isOpen_Iio
  · exact isOpen_Ioi

-- Compatible local a.e. classes on two overlapping domains glue by an actual linear equivalence.
def glueCompatibleLp (p : ℝ≥0∞) :
    ANNS.AEGluing.locallyLpCompatible volume domains p ≃ₗ[ℂ]
      ANNS.LocalLp.classes p volume (⋃ i,domains i) :=
  (ANNS.AEGluing.coverLpEquiv volume domains p domains_open).symm

-- Two arbitrary continuous Hermitian metrics are comparable by proved geometry.
local instance : MeasurableSpace (TotalSpace ℂ (Trivial ℝ ℂ)) := borel _
local instance : BorelSpace (TotalSpace ℂ (Trivial ℝ ℂ)) := ⟨rfl⟩

example (g h : ANNS.HermitianMetric.ContinuousMetric ℂ (Trivial ℝ ℂ))
    (s : ∀ x : ℝ,Trivial ℝ ℂ x) (p : ℝ≥0∞)
    (hs : AEMeasurable (fun x ↦ (⟨x,s x⟩ : TotalSpace ℂ (Trivial ℝ ℂ))) volume) :
    ANNS.LocalLp.On (fun x ↦ g.metricNorm x (s x)) p volume univ ↔
      ANNS.LocalLp.On (fun x ↦ h.metricNorm x (s x)) p volume univ := by
  apply g.localLp_metricNorm_iff s h p
  simpa only [Measure.restrict_univ] using hs

end LocalChartsExample
