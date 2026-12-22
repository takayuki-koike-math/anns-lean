module

public import ANNSUedaBridge.CollarBranches

/-! # ANNS III.3.12. Uniform inverse neighborhoods in the two copies. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}


theorem Collar.second_buffer (d : Collar A F J) (hl : -1/32 < z.re + A)
    (hr : z.re-A < 1/32) (hy : 3 < |z.im|) :
    Buffer (second A F J) z := by
  refine ⟨d.second_near,fun w hw => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := abs_lt.mp ((re_sub_dist w z).trans_lt hw)
  obtain ⟨hi₁,hi₂⟩ := abs_lt.mp ((im_sub_dist w z).trans_lt hw)
  apply d.second_reg (by linarith) (by linarith)
  rw [lt_abs] at *
  rcases hy with h|h
  · left; linarith
  · right; linarith

theorem Collar.buffer (d : Collar A F J) (hl : -1/32 < z.re)
    (hr : z.re-A < 1/32) (hy : 3 < |z.im| ∨ z.re-A < -2) :
    Buffer J z := by
  refine ⟨fun w => (d.near w).trans (by norm_num),fun w hw => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := abs_lt.mp ((re_sub_dist w z).trans_lt hw)
  obtain ⟨hi₁,hi₂⟩ := abs_lt.mp ((im_sub_dist w z).trans_lt hw)
  apply d.reg w (by linarith) (by linarith)
  rcases hy with h|h
  · rcases lt_abs.mp h with t|t
    · left; linarith
    · right; left; linarith
  right; right; linarith

end Renormalization
end
end ANNS.ChapterIII.Dynamics
