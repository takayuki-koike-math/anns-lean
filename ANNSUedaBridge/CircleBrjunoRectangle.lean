module

public import ANNSUedaBridge.CircleBrjunoWave

/-! # ANNS III.3.11. Shifting a Fourier contour within the analytic strip. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}

open scoped Interval

def coeff (F : ℂ → ℂ) (l : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, wv (-l) x * F x
def modeAt (F : ℂ → ℂ) (l : ℤ) (z : ℂ) := wv l z * coeff F l

theorem line_mem (hy : |y| ≤ r) (x : ℝ) : ↑x + ↑y * I ∈ band r := by
  simp [band, hy]

theorem Signal.slide (h : Signal F r M) (l : ℤ) (hy : |y| ≤ r) :
    coeff F l = ∫ x in (0:ℝ)..1, wv (-l) (x + y*I) * F (x + y*I) := by
  let g := fun z => wv (-l) z * F z
  have hz : DifferentiableOn ℂ g ([[ (0:ℝ),1 ]] ×ℂ [[(0:ℝ),y]]) := by
    intro z hm
    have v : z ∈ band r := by
      have k : z.im ∈ uIcc (0:ℝ) y := hm.2
      rw [uIcc] at k
      change |z.im| ≤ r
      rw [abs_le]
      exact ⟨le_trans (le_min (by linarith [h.pos]) (abs_le.mp hy).1) k.1,
        k.2.trans (max_le h.pos.le (abs_le.mp hy).2)⟩
    exact ((wv_hol _ z).mul (h.analytic z v)).differentiableAt.differentiableWithinAt
  have a := integral_boundary_rect_eq_zero_of_differentiableOn g 0 (⟨1,y⟩:ℂ) hz
  have w : (∫ u in (0:ℝ)..y, g (1 + u*I)) = ∫ u in (0:ℝ)..y, g (u*I) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : |u| ≤ r :=
      abs_le.mpr ⟨le_trans (le_min (by linarith [h.pos]) (abs_le.mp hy).1) hu.1,
        hu.2.trans (max_le h.pos.le (abs_le.mp hy).2)⟩
    have m : ↑u * I ∈ band r := by simpa using line_mem hu' 0
    dsimp only [g]
    rw [add_comm 1,wv_period,h.period _ m]
  simp only [zero_re,zero_im,ofReal_zero,ofReal_one,zero_mul,add_zero,zero_add,w,
    add_sub_cancel_right] at a
  exact sub_eq_zero.mp a

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
