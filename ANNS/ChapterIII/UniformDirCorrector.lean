module

public import ANNS.ChapterIII.UniformDirDefect

/-! # ANNS III.2.176. The real Euler equation and the weak field near the pole. -/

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


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

structure Correct (D : Surface A) (p : X) (H : X → ℂ) (Y : D.Hilbert) : Prop where
  exactField : Y ∈ D.exactSpace
  euler : ∀ v : X → ℝ,D.Test v →
    (∫ x, ((defect D p H x + Y x) * conj (D.grad v x)).re ∂D.μ) = 0

include L in
theorem corrector [T2Space X] : ∃ Y,Correct D p H Y := by
  obtain ⟨Y,he,hy⟩ := project L.defect_mem.neg
  refine ⟨Y,he,fun v hv => ?_⟩
  have h (x : X) : (((-defect D p H) x - Y x) * conj (D.grad v x)).re =
      -((defect D p H x + Y x) * conj (D.grad v x)).re := by
    rw [Pi.neg_apply,sub_eq_add_neg,← neg_add,neg_mul,Complex.neg_re]
  have hh := hy v hv
  simp_rw [h] at hh
  rwa [integral_neg,neg_eq_zero] at hh

variable [T2Space X] {Y : D.Hilbert}

theorem Correct.near (h : Correct D p H Y) (hS : ∀ x ∈ S,defect D p H x = 0) :
    D.Weak (⇑Y) S := by
  intro v hv he
  have hm := hv.pairing (Lp.memLp Y)
  apply Complex.ext
  · refine Eq.trans (integral_re hm).symm (Eq.trans ?_ (h.euler v hv))
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport v
    · rw [hS x (he hx),zero_add]; rfl
    rw [D.grad_out hx,map_zero,mul_zero,mul_zero]
    rfl
  · exact (integral_im hm).symm.trans (closed h.exactField hv)

end Source

end Surface

end ANNS.ChapterIII.Uniformization
