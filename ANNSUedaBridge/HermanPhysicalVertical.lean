module

public import ANNSUedaBridge.HermanPhysicalBuffer

/-! # ANNS III.3.11. Lower bound on the height after welding. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.window_tangent (a : PeriodData A d r F J) (i : z ∈ centralWindow A) :
    HasDerivAt (fun z => J z-z) (deriv J z-1) z :=
  ((a.chart.buffer (a.window_interior i)).hol z (by simp)).hasDerivAt.sub (hasDerivAt_id' z)

theorem PeriodData.window_lower (a : PeriodData A d r F J) (i : z ∈ centralWindow A) :
    999/1000 * |z.im| ≤ |(J z).im| := by
  have q := (window_convex A).norm_image_sub_le_of_norm_deriv_le
    (fun _ u => (a.window_tangent u).differentiableAt)
    (fun w u => by
      rw [(a.window_tangent u).deriv]
      exact a.chart.deriv_bound (a.window_interior u)) (window_axis i) i
  have h := (abs_im_le_norm _).trans q
  have b : (J z.re).im = 0 := by rw [← a.chart.real,ofReal_im]
  rw [sub_im,sub_im,sub_im,b,ofReal_im,sub_zero,sub_zero,vertical_norm,abs_sub_comm] at h
  linarith [abs_sub_abs_le_abs_sub z.im (J z).im]
end Herman
end
end ANNS.ChapterIII.Dynamics
