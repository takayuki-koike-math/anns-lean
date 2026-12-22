module

public import ANNS.ChapterIII.UniformDirTransfer
public import ANNS.ChapterIII.DirichletCurl

/-! # ANNS III.2.176. The wedge of two exact real differentials in a scalar chart. -/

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

def wedge (D : Surface A) (u v : X → ℝ) (x : X) : ℝ :=
  (D.grad u x * conj (D.grad v x)).im

theorem wedge_out (D : Surface A) (u : X → ℝ) (h : x ∉ tsupport v) :
    D.wedge u v x = 0 := by simp [wedge,D.grad_out h]

theorem wedge_conformal (a b c : ℂ) {r : ℝ} (h : r * ‖a‖ ^ 2 = 1) :
    r * (a * b * conj (a * c)).im = (b * conj c).im := by
  have he : a * b * conj (a * c) = (↑(‖a‖ ^ 2) : ℂ) * (b * conj c) := by
    rw [map_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    ring
  rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,← mul_assoc,h,one_mul]

theorem wedge_meas [MeasurableSpace X] [BorelSpace X] (hv : D.Test v)
    (hu : ∀ x ∈ tsupport v,D.C u x) : Measurable (D.wedge u v) := by
  have he : D.wedge u v = fun y => ((tsupport v).indicator (D.grad u) y * conj (D.grad v y)).im := by
    funext x
    by_cases h : x ∈ tsupport v
    · rw [indicator_of_mem h]; rfl
    simp [indicator_of_notMem h,D.wedge_out u h]
  rw [he]
  exact Complex.continuous_im.measurable.comp ((grad_on (isClosed_tsupport _).measurableSet hu).mul
    (Complex.continuous_conj.measurable.comp (grad_measurable hv.smooth)))

theorem wedge_pull (hv : D.Test v) (hu : ∀ x ∈ tsupport v,D.C u x)
    (hz : z ∈ (D.c i).target) :
    D.ρ i z • D.wedge u v ((D.c i).symm z) =
    (Planar.grad (u ∘ (D.c i).symm) z * conj (Planar.grad (move (D.c i) v) z)).im := by
  rw [Planar.grad_congr (move_eq hz)]
  by_cases h : (D.c i).symm z ∈ tsupport v
  · rw [wedge,grad_chart hz (hu _ h),grad_chart hz (hv.smooth _),smul_eq_mul]
    exact wedge_conformal _ _ _ (frame_chart hz)
  have he : v ∘ (D.c i).symm =ᶠ[𝓝 z] fun _ => (0:ℝ) :=
    (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto ((D.c i).symm.continuousAt hz)
  simp [D.wedge_out u h,Planar.grad_congr he,Planar.grad_const]

end Surface

end ANNS.ChapterIII.Uniformization
