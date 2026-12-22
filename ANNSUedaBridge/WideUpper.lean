module

public import ANNSUedaBridge.WideMean

/-! # ANNS III.3.11. The imaginary part on an upper horizontal line. -/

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
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem Wide.above (a : Wide V F θ r) (hy : 0 < y) (l : y ≤ r) (x : ℝ) :
    -y < (motion F θ (x+y*I)).im := by
  let g := fun t : ℝ => (motion F θ (t+y*I)).im
  have v : ∀ t, g t ≠ -y := by
    intro t h
    apply a.nonreal hy l t
    simp [g,motion] at h
    linarith
  obtain ⟨M,b⟩ := a.signal
  have m : |y| ≤ r := by rwa [abs_of_pos hy]
  have c : Continuous g := Complex.continuous_im.comp (b.horizontal m)
  have p : ∃ t, -y < g t := by
    by_contra! j
    have t := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (c.intervalIntegrable _ _) (intervalIntegrable_const (c := -y)) (fun z _ => j z)
    rw [show (∫ t in (0:ℝ)..1, g t) = 0 from b.im_zero a.axis m,
      intervalIntegral.integral_const] at t
    simp at t
    linarith
  obtain ⟨t,w⟩ := p
  change -y < g x
  by_contra! u
  obtain ⟨s,hs⟩ := intermediate_value_univ x t c (show -y ∈ Icc (g x) (g t) from ⟨u,w.le⟩)
  exact v s hs

theorem Wide.line_imag (a : Wide V F θ r) (hy : 0 < y) (l : y ≤ r) (x : ℝ) :
    |(motion F θ (x+y*I)).im| ≤ (motion F θ (x+y*I)).im + 2*y := by
  rw [abs_le]
  constructor <;> linarith [a.above hy l x]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
