module

public import ANNSUedaBridge.HermanGermError

/-! # ANNS III.3.11. An analytic Abel coordinate for every positive analytic lift. -/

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
theorem SmoothPair.fundamental (s : SmoothPair T)
    (p : 0 < (T:CircleDeg1Lift).translationNumber) : ∃ b, Fundamental T b := by
  obtain ⟨b,h⟩ := s.path p
  obtain ⟨k,t⟩ := h.fundamental s
  exact ⟨b ∘ k,t⟩

theorem SmoothPair.normalize (s : SmoothPair T)
    (p : 0 < (T:CircleDeg1Lift).translationNumber) : ∃ A : ℝ ≃o ℝ, Normalizes T A := by
  obtain ⟨b,h⟩ := s.fundamental p
  obtain ⟨A,a,_⟩ := h.normalize s p
  exact ⟨A,a⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
