module

public import ANNS.ChapterIII.UniformDirTruncate

/-! # ANNS III.2.176. Local gradient pairings away from the marked point. -/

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

theorem pair_local [T2Space X] (hv : D.Test v) (hu : ∀ x,x ≠ p → D.C u x)
    (hk : HasCompactSupport u) (he : p ∉ tsupport v) :
    Integrable (fun x => D.grad u x * conj (D.grad v x)) D.μ := by
  obtain ⟨w,hw,h⟩ := truncate hk hu (isClosed_tsupport v) he
  apply (hv.pairing hw.mem).congr
  filter_upwards with x
  by_cases hx : x ∈ tsupport v
  · rw [D.grad_congr (h x hx)]
  simp [D.grad_out hx]

theorem Test.pair_re (hv : D.Test v) (h : MemLp W 2 D.μ) :
    Integrable (fun x => (W x * conj (D.grad v x)).re) D.μ := (hv.pairing h).re

theorem Test.pair_im (hv : D.Test v) (h : MemLp W 2 D.μ) :
    Integrable (fun x => (W x * conj (D.grad v x)).im) D.μ := (hv.pairing h).im

theorem pair_zero (hm : Integrable W D.μ) (hr : (∫ x,(W x).re ∂D.μ) = 0)
    (hi : (∫ x,(W x).im ∂D.μ) = 0) : ∫ x,W x ∂D.μ = 0 :=
  Complex.ext ((integral_re hm).symm.trans hr) ((integral_im hm).symm.trans hi)

end Surface

end ANNS.ChapterIII.Uniformization
