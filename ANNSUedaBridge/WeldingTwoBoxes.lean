module

public import ANNSUedaBridge.WeldingGreenBox

/-! # ANNS III.3.11. The two inner horizontal integrals are the only boundary terms. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

def twoBoxes (r t : ℝ) := box r t r ∪ box r (-r) (-t)

theorem measurable_twoBoxes (r t : ℝ) : MeasurableSet (twoBoxes r t) :=
  (box_measurable _ _ _).union (box_measurable _ _ _)

theorem top_bottom_zero (s : ∀ z, r ≤ ‖z‖ → F z = 0) (a : r ≤ |t|) :
    lineIntegral F r t = 0 := by
  have e (x : ℝ) : F (x + t * I) = 0 :=
    s _ (a.trans (by simpa using Complex.abs_im_le_norm (x + t * I)))
  simp [lineIntegral,e]

theorem two_boxes_boundary (h : 0 < t) (v : t < r)
    (s : ∀ z, r ≤ ‖z‖ → F z = 0)
    (a : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℝ F z)
    (b : Integrable (toSeam F)) :
    lineIntegral F r t - lineIntegral F r (-t) = ∫ z in twoBoxes r t, toSeam F z := by
  have i := box_boundary (h.trans v) v.le s
    (fun z hz => a z (h.trans_le hz.1).ne') b
  have j := box_boundary (h.trans v) (neg_le_neg v.le) s
    (fun z hz => a z (hz.2.trans_lt (neg_lt_zero.mpr h)).ne) b
  rw [top_bottom_zero s (le_abs_self r),sub_zero] at i
  rw [top_bottom_zero s (by rw [abs_neg]; exact le_abs_self r : r ≤ |-r|),zero_sub] at j
  have l : Disjoint (box r t r) (box r (-r) (-t)) := by
    rw [Set.disjoint_left]
    exact fun z m n => not_lt_of_ge (n.2.2.trans (neg_nonpos.mpr h.le)) (h.trans m.2.1)
  rw [twoBoxes,setIntegral_union l (box_measurable _ _ _) b.integrableOn b.integrableOn,
    ← i,← j,sub_eq_add_neg]

end Welding
end
end ANNS.ChapterIII.Dynamics
