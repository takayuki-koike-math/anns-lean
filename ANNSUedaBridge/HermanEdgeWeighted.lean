module

public import ANNSUedaBridge.HermanEdgeSupport

/-! # ANNS III.3.11. Weighted horizontal slices give the original cylinder envelope. -/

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
def cutSlice (c : ℝ) (g : ℝ → ℂ) (F : ℂ → ℂ) (y x : ℝ) :=
  g (y+c) * sliceAt F (y+c) x

theorem EdgeWeight.estimate (u : EdgeWeight d c g) (a : g (y+c) ≠ 0)
    (n : 0 ≤ M) (h : ‖z‖ ≤ M * Real.exp (|y+c|-d)) :
    ‖g (y+c) * z‖ ≤ M * Real.exp 2 * envelope y := by
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (u.bound _)).trans
  apply h.trans
  rw [envelope,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ n
  have j := u.centre _ a
  rw [add_sub_cancel_right] at j
  exact Real.exp_le_exp.mpr (by linarith)

theorem EdgeWeight.row (u : EdgeWeight d c g) (p : EdgeJet d 3 M F) (y : ℝ) :
    InnerJet (M * Real.exp 2 * envelope y)
      (cutSlice c g F y) (cutSlice c g (deriv F) y) (cutSlice c g (deriv (deriv F)) y) := by
  by_cases j : g (y+c) = 0
  · unfold cutSlice
    simp only [j,zero_mul]
    have a := mul_nonneg (mul_nonneg p.nonneg (Real.exp_pos 2).le) (envelope_pos y).le
    exact ⟨fun _ _ => hasDerivAt_const _ _,fun _ _ => hasDerivAt_const _ _,
      fun _ _ => continuousAt_const,fun _ _ => by simpa using a,
      fun _ _ => by simpa using a,fun _ _ => by simpa using a⟩
  have b := p.slice (u.width _ j)
  exact ⟨fun x l => (b.step x l).const_mul _,fun x l => (b.next x l).const_mul _,
    fun x l => continuousAt_const.mul (b.cont x l),
    fun x l => u.estimate j p.nonneg (b.size x l),
    fun x l => u.estimate j p.nonneg (b.first x l),
    fun x l => u.estimate j p.nonneg (b.second x l)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
