module

public import ANNSUedaBridge.HermanGermSignal

/-! # ANNS III.3.11. Analyticity of the real inverse on a sufficiently wide band. -/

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
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
open CircleKAM CircleDeg1Lift Renormalization
variable {D θ α : ℝ} {ι : ℝ ≃o ℝ} {n : ℕ}
theorem BoundedLift.smooth_pair (a : BoundedLift T F θ r) (p : 2 ≤ r) : SmoothPair T := by
  have t : AnalyticOnNhd ℝ (T:CircleDeg1Lift) univ := by
    intro x _
    have q := (a.hol _ (real_mem a.pos.le x)).re_ofReal
    simp only [a.real,ofReal_re] at q
    exact q
  refine ⟨t,?_⟩
  intro x _
  let k := (↑T⁻¹:CircleDeg1Lift)
  have q : AnalyticAt ℝ (k ∘ (T:CircleDeg1Lift)) (k x) := by
    rw [show k ∘ (T:CircleDeg1Lift) = id from funext (units_inv_apply_apply T)]
    exact analyticAt_id
  have u := (analyticAt_comp_iff_of_deriv_ne_zero (t _ (mem_univ (k x)))
    (a.tangent p _).ne').mp q
  change AnalyticAt ℝ k ((T:CircleDeg1Lift) ((↑T⁻¹:CircleDeg1Lift) x)) at u
  rwa [units_apply_inv_apply] at u

theorem InverseStep.real_obstruction (b : InverseStep D) (l : 1 ≤ D)
    (h : Irrational θ) (o : ¬ IsHerman θ) : RealObstruction θ := by
  obtain ⟨_,_,T,_,p,j⟩ := b.late l h o (show (0:ℝ) < 2 by norm_num) 0
  exact RealObstruction.tail h ⟨T,p.smooth_pair le_rfl,p.number,j⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
