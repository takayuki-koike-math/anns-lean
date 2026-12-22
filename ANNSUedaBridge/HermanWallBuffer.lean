module

public import ANNSUedaBridge.HermanWallExistence
public import ANNSUedaBridge.CollarInverse

/-! # ANNS III.3.11. Cauchy disks on the larger real interval and away from both seams. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
def wallInterior (A d : ℝ) := {z : ℂ | -1/25 ≤ z.re ∧ z.re-A ≤ 1/25 ∧
    (|z.im| ≤ d-2 ∨ d+3 ≤ |z.im| ∨ z.re-A ≤ -2)}

theorem Welded.buffer (h : Welded A d F J) (v : z ∈ wallInterior A d) : Buffer J z := by
  refine ⟨fun w => (h.near w).trans (by norm_num),?_⟩
  intro w l
  obtain ⟨i,a,wz⟩ := v
  rw [dist_eq_norm] at l
  have x := abs_lt.mp ((abs_re_le_norm _).trans_lt l)
  have y := (abs_im_le_norm _).trans_lt l
  rw [sub_re] at x
  rw [sub_im] at y
  apply AnalyticAt.differentiableAt
  apply h.reg (by linarith) (by linarith)
  rcases wz with b|b|b
  · exact Or.inl (by linarith [abs_sub_abs_le_abs_sub w.im z.im])
  · have u := abs_sub_abs_le_abs_sub z.im w.im
    rw [abs_sub_comm] at u
    exact Or.inr (Or.inl (by linarith))
  exact Or.inr (Or.inr (by linarith))

theorem Welded.inside (h : Welded A d F J) (i : -1/25 ≤ x) (a : x-A ≤ 1/25) :
    (x:ℂ) ∈ wallInterior A d := by
  refine ⟨i,a,Or.inl ?_⟩
  rw [ofReal_im,abs_zero]
  linarith [h.tall]
end Herman
end
end ANNS.ChapterIII.Dynamics
