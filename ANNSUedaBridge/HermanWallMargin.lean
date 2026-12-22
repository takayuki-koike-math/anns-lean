module

public import ANNSUedaBridge.HermanWallPullback

/-! # ANNS III.3.11. Uniform margins for the inverse correction. -/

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
theorem wall_margin (c : RealCorrection A u G B P) (b : 8*u ≤ 1/1000000) (z : ℂ) :
    |(P.symm z).re-z.re| ≤ 1/1000000 ∧ |(P.symm z).im-z.im| ≤ 1/1000000 := by
  have a := (c.back z).trans b
  exact ⟨(abs_re_le_norm _).trans a,(abs_im_le_norm _).trans a⟩

theorem RealCorrection.inside_wall (c : RealCorrection A u G B P) (b : 8*u ≤ 1/1000000)
    (v : z ∈ weldZone A d) : P.symm z ∈ wallRegion A d := by
  obtain ⟨i,a,w⟩ := v
  obtain ⟨x,y⟩ := wall_margin c b z
  obtain ⟨m,n⟩ := abs_le.mp x
  refine ⟨by linarith,by linarith,?_⟩
  rcases w with w|w|w
  · exact Or.inl (by linarith [abs_sub_abs_le_abs_sub (P.symm z).im z.im])
  · have e := abs_sub_abs_le_abs_sub z.im (P.symm z).im
    rw [abs_sub_comm] at e
    exact Or.inr (Or.inl (by linarith))
  exact Or.inr (Or.inr (by linarith))
end Herman
end
end ANNS.ChapterIII.Dynamics
