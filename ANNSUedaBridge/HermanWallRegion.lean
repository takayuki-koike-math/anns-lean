module

public import ANNSUedaBridge.HermanWallLocal

/-! # ANNS III.3.11. Validity of both reflected equations on the required open region. -/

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
def wallRegion (A d : ℝ) := {z : ℂ | -1/12 < z.re ∧ z.re-A < 1/12 ∧
    (|z.im| < d ∨ d+1 < |z.im| ∨ z.re-A < -1/2)}

theorem wallRegion_conj (v : z ∈ wallRegion A d) : conj z ∈ wallRegion A d := by
  simpa [wallRegion] using v

theorem Slopes.wall_region (p : Slopes N) (l : 1 ≤ A) (s : 0 ≤ d) (j : EdgeJet d 4 M F)
    (v : z ∈ wallRegion A d) :
    LocalRatio 1 (wallBar A d F) (wallDz A d F) (wallJoin A d F) z := by
  obtain ⟨i,a,w⟩ := v
  rcases w with w|w
  · rcases lt_or_ge (z.re-A) (-1/2) with b|b
    · exact p.off_ratio l s j i a (Or.inr b)
    have h : |z.re-A| < 1 := abs_lt.mpr (by constructor <;> linarith)
    refine ⟨valDz A F z,valBar A F z,?_,?_⟩
    · apply HasFDerivAt.congr_of_eventuallyEq _ (wall_local_blend h w)
      exact blend_derivative (j.reg _ (by rw [sub_re,ofReal_re];linarith)
        (by rw [sub_im,ofReal_im,sub_zero];linarith))
    rw [compress_unit]
    exact p.wall_ratio l j i a w.le
  exact p.off_ratio l s j i a w
end Herman
end
end ANNS.ChapterIII.Dynamics
