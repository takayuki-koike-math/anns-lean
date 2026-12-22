module

public import ANNS.ChapterIII.UniformDirNull

/-! # ANNS III.2.176. Reading square-integrable differentials in a conformal coordinate. -/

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

/-- Scalar coefficient in the ordinary coordinate differential dz. -/
def read (D : Surface A) (i : X) (W : X → ℂ) (z : ℂ) :=
  W ((D.c i).symm z) / D.frame i ((D.c i).symm z)

theorem read_sq (hz : z ∈ (D.c i).target) (W : X → ℂ) :
    D.ρ i z • ‖W ((D.c i).symm z)‖ ^ 2 = ‖D.read i W z‖ ^ 2 := by
  rw [smul_eq_mul,read,norm_div,div_pow,eq_div_iff (pow_ne_zero 2
    (norm_ne_zero_iff.mpr (frame_ne ((D.c i).map_target hz)))),mul_comm (D.ρ i z),
    mul_assoc,frame_chart hz,mul_one]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [SigmaCompactSpace X] in
theorem read_meas (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) (hm : Measurable W) :
    AEStronglyMeasurable (D.read i W) (volume.restrict U) := by
  have he := ((D.c i).continuousOn_symm.mono hu).aemeasurable (μ:=volume) ho
  have hg := grad_on (D.c i).open_source.measurableSet
    (fun _ hx => (D.analytic (TranslationCurve.chart_good hx)).re)
  apply ((hm.comp_aemeasurable he).div (hg.comp_aemeasurable he)).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem ho] with z hz
  have h := (D.c i).map_target (hu hz)
  rw [Pi.div_apply,comp_apply,comp_apply,indicator_of_mem h,read,frame_coord h]

theorem read_mem (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target) (hm : Measurable W)
    (h : MemLp W 2 (D.μ.restrict ((D.c i).symm '' U))) :
    MemLp (D.read i W) 2 (volume.restrict U) := by
  apply (memLp_two_iff_integrable_sq_norm (read_meas ho hu hm)).mpr
  have hj := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  refine ((integrable_symm ho hu hj.aestronglyMeasurable).mp hj).congr ?_
  filter_upwards [ae_restrict_mem ho] with z hz
  exact read_sq (hu hz) W

theorem integrable_read (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target)
    (hf : volume U < ⊤) (hm : Measurable W) (h : MemLp W 2 (D.μ.restrict ((D.c i).symm '' U))) :
    Integrable (U.indicator (D.read i W)) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hf⟩
  exact (integrable_indicator_iff ho).mpr ((read_mem ho hu hm h).integrable (by norm_num))

end Surface

end ANNS.ChapterIII.Uniformization
