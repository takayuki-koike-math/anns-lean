module

public import ANNSUedaBridge.HermanPhysicalWindow

/-! # ANNS III.3.11. The inverse of the welded chart in the central window. -/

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
theorem PeriodData.window_back (a : PeriodData A d r F J) (i : z ∈ centralWindow A) :
    J (invFun J z) = z :=
  (a.chart.buffer (a.window_interior i)).back (by simp)

theorem PeriodData.window_error (a : PeriodData A d r F J) (i : z ∈ centralWindow A) :
    ‖invFun J z - z‖ ≤ 1/100000 := by
  have h := a.chart.near (invFun J z)
  rwa [a.window_back i,norm_sub_rev] at h

theorem PeriodData.window_horizontal (a : PeriodData A d r F J) (i : z ∈ centralWindow A) :
    |(invFun J z).re-z.re| ≤ 1/100000 :=
  (abs_re_le_norm _).trans (a.window_error i)

theorem PeriodData.window_inverse (a : PeriodData A d r F J)
    (i : z.re ∈ Icc (-1/1000) (A+1/1000)) (h : z ∈ band 2) :
    invFun J z ∈ centralWindow A := by
  have k := small_window i h
  have p := abs_le.mp (a.window_horizontal k)
  have u := (abs_im_le_norm _).trans (a.window_error k)
  rw [sub_im] at u
  change |z.im| ≤ 2 at h
  change (invFun J z).re ∈ Icc (-1/100) (A+1/100) ∧ |(invFun J z).im| ≤ 3
  exact ⟨⟨by linarith [i.1],by linarith [i.2]⟩,by
    linarith [abs_sub_abs_le_abs_sub (invFun J z).im z.im]⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
