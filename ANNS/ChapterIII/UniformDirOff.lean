module

public import ANNS.ChapterIII.UniformDirCorrector
public import ANNS.ChapterIII.UniformDirPairing

/-! # ANNS III.2.176. The corrected field satisfies the weak equations away from the pole. -/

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

namespace Source

variable {H : X → ℂ} (L : D.Source p H)


theorem real_part (a b c d : ℂ) :
    ((a+c)*conj d).re = ((a - Complex.I*b+c)*conj d).re - (b*conj d).im := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.I_re,Complex.I_im]
  ring

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable [T2Space X] {Y : D.Hilbert}

include L in
theorem Correct.off (h : Correct D p H Y) (hp : p ∉ S) :
    D.Weak (fun x => D.grad (fun y => (H y).re) x + Y x) S := by
  intro v hv he
  have ht : p ∉ tsupport v := fun e => hp (he e)
  have hs (x : X) (hx : x ∈ tsupport v) := L.smooth x (fun e => ht (e ▸ hx))
  have hr := stokes hv (fun x hx => (hs x hx).re)
  have hi := stokes hv (fun x hx => (hs x hx).im)
  have hy := Lp.memLp Y
  apply pair_zero
  · have hm := (pair_local hv (fun x hx => (L.smooth x hx).re) L.compact_re ht).add (hv.pairing hy)
    exact hm.congr (ae_of_all _ fun _ => (add_mul _ _ _).symm)
  · have ej := (L.defect_mem.add hy)
    have hq : Integrable (fun x => ((defect D p H x + Y x) * conj (D.grad v x)).re) D.μ :=
      hv.pair_re ej
    refine Eq.trans (integral_congr_ae ?_) ((integral_sub hq hi.1).trans ?_)
    · filter_upwards with x
      by_cases hx : x ∈ tsupport v
      · rw [defect_eq D H (show x ≠ p from fun e => ht (e ▸ hx))]
        exact real_part _ _ _ _
      simp [wedge,D.grad_out hx]
    rw [h.euler _ hv,hi.2,sub_zero]
  · refine Eq.trans (integral_congr_ae ?_) ((integral_add hr.1 (hv.pair_im hy)).trans ?_)
    · filter_upwards with x
      rw [add_mul,Complex.add_im]; rfl
    rw [hr.2,closed h.exactField hv,add_zero]

end Source

end Surface

end ANNS.ChapterIII.Uniformization
