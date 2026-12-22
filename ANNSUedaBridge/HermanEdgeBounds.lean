module

public import ANNSUedaBridge.HermanEdgeCorrection
public import ANNSUedaBridge.HermanRowsSources

/-! # ANNS III.3.11. Analytic estimates at a pair of heights with a free margin. -/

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
structure EdgeJet (d r M : ℝ) (F : ℂ → ℂ) : Prop where
  nonneg : 0 ≤ M
  reg : ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ d+r → AnalyticAt ℂ F z
  bound : ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ d+r →
    ‖F z‖ ≤ M * Real.exp (|z.im|-d-r)

theorem EdgeJet.trim (p : EdgeJet d r M F) (l : t ≤ r) : EdgeJet d t M F := by
  refine ⟨p.nonneg,fun z i j => p.reg z (i.trans l) (by linarith),?_⟩
  intro z i j
  exact (p.bound z (i.trans l) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) p.nonneg)

theorem edge_ball (i : |z.re| ≤ r) (j : |z.im| ≤ d+r) (q : w ∈ closedBall z 1) :
    |w.re| ≤ r+1 ∧ |w.im| ≤ d+(r+1) ∧ |w.im| ≤ |z.im|+1 := by
  rw [mem_closedBall,dist_eq_norm] at q
  have a := (abs_re_le_norm _).trans q
  have b := (abs_im_le_norm _).trans q
  rw [sub_re] at a
  rw [sub_im] at b
  have u : |w.im| ≤ |z.im|+1 := by linarith [abs_sub_abs_le_abs_sub w.im z.im]
  exact ⟨by linarith [abs_sub_abs_le_abs_sub w.re z.re],by linarith,u⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
