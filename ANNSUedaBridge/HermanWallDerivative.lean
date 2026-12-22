module

public import ANNSUedaBridge.HermanWallBuffer

/-! # ANNS III.3.11. Quantitative derivative bound in the interior. -/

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
theorem Welded.deriv_bound (h : Welded A d F J) (v : z ∈ wallInterior A d) :
    ‖deriv J z-1‖ ≤ 1/1000 := by
  have b := h.buffer v
  have e : DifferentiableOn ℂ (fun w => J w-w) (closedBall z (1/100)) := by
    intro w p
    exact ((b.hol w ((mem_closedBall.mp p).trans_lt (by norm_num))).sub
      differentiableAt_id).differentiableWithinAt
  have u := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/100)
    (f := fun w => J w-w) (c := z) (C := 1/100000)
    (by apply DifferentiableOn.diffContOnCl; rw [closure_ball _ (by norm_num)]; exact e)
    (fun w _ => h.near w)
  have a := (b.hol z (by simp)).hasDerivAt
  rw [← (a.sub (hasDerivAt_id' z)).deriv]
  exact u.trans (by norm_num)

theorem Welded.axis_hol (h : Welded A d F J) (i : -1/25 ≤ x) (a : x-A ≤ 1/25) :
    AnalyticAt ℝ (fun t : ℝ => (J t).re) x :=
  ((h.buffer (h.inside i a)).reg (mem_closedBall_self (by norm_num))).re_ofReal

theorem Welded.axis_pos (h : Welded A d F J) (i : -1/25 ≤ x) (a : x-A ≤ 1/25) :
    0 < deriv (fun t : ℝ => (J t).re) x := by
  have u := h.inside i a
  have e := (h.buffer u).hol x (by simp)
  have v := (abs_le.mp ((abs_re_le_norm _).trans (h.deriv_bound u))).1
  rw [sub_re,one_re] at v
  rw [e.hasDerivAt.real_of_complex.deriv]
  linarith
end Herman
end
end ANNS.ChapterIII.Dynamics
