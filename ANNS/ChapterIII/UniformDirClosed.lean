module

public import ANNS.ChapterIII.UniformDirStokes
public import ANNS.ChapterIII.UniformDirProjection

/-! # ANNS III.2.176. Weak closedness of the real Dirichlet subspace. -/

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

theorem Test.pairing (hv : D.Test v) (h : MemLp W 2 D.μ) :
    Integrable (fun x => W x * conj (D.grad v x)) D.μ := by
  have hb : MemLp (fun x => conj (D.grad v x)) 2 D.μ := by
    apply (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_conj.measurable.comp (grad_measurable hv.smooth)).aestronglyMeasurable)).mpr
    simpa using hv.mem.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  exact h.integrable_mul hb

theorem Test.inner_im (hv : D.Test v) (Y : D.Hilbert) :
    (inner ℂ hv.field Y).im = ∫ x, (Y x * conj (D.grad v x)).im ∂D.μ := by
  rw [integral_complex (Y:=Y) EventuallyEq.rfl hv.field_ae]
  exact (integral_im (hv.pairing (Lp.memLp Y))).symm

theorem closed [T2Space X] {Y : D.Hilbert} (hY : Y ∈ D.exactSpace) (hv : D.Test v) :
    (∫ x,(Y x * conj (D.grad v x)).im ∂D.μ) = 0 := by
  have hc : IsClosed {Z : D.Hilbert | (inner ℂ hv.field Z).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp (continuous_const.inner continuous_id)) continuous_const
  rw [← hv.inner_im]
  refine (show Y ∈ {Z : D.Hilbert | (inner ℂ hv.field Z).im = 0} from
    closure_minimal (s:=(D.tests : Set D.Hilbert)) ?_ hc hY)
  rintro Z ⟨u,hu,he⟩
  change (inner ℂ hv.field Z).im = 0
  rw [hv.inner_im]
  refine Eq.trans (integral_congr_ae ?_) (stokes hv (fun x _ => hu.smooth x)).2
  filter_upwards [he] with x h
  rw [h]
  rfl

end Surface

end ANNS.ChapterIII.Uniformization
