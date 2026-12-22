module

public import ANNSUedaBridge.HermanCycleInteger

/-! # ANNS III.3.11. The same geometric step would also give local sharpness for non-Brjuno angles. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
theorem InverseStep.wide_obstruction (b : InverseStep D) (l : 1 ≤ D)
    (h : Irrational θ) (o : ¬ IsBrjuno θ) : WideObstruction θ := by
  intro r p
  obtain ⟨_,s⟩ := non_brjuno_schedule h o l (r+3)
  obtain ⟨V,F,v,c⟩ := s.counterexample b p (by linarith)
  have a := v.add_int ⌊θ⌋
  have j : (↑⌊θ⌋:ℝ) + alpha θ 0 = θ := by rw [alpha_zero,add_comm,Int.fract_add_floor]
  rw [j] at a
  refine ⟨_,_,a.toWide,fun t => c (remove_integer ⌊θ⌋ ?_)⟩
  rw [j]
  exact t

theorem InverseStep.local_obstruction (b : InverseStep D) (l : 1 ≤ D)
    (h : Irrational θ) : LocalObstruction θ ↔ ¬ IsBrjuno θ :=
  ⟨fun a => a.not_brjuno h,
    fun o => (wide_iff_local_obstruction θ).mp (b.wide_obstruction l h o)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
