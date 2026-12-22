module

public import ANNSUedaBridge.HermanGermMargin

/-! # ANNS III.3.11. The transition through the right inverse has derivative one. -/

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
theorem EndpointPath.transition (h : EndpointPath T b₁) (s : SmoothPair T) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 1 ∧ HasDerivAt g 1 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), b₁ (g x) = (T:CircleDeg1Lift) (b₁ x) := by
  obtain ⟨q,a,k,t⟩ := h.inverse
  let v := (T:CircleDeg1Lift) ∘ b₁
  have e : v 0 = b₁ 1 := by simp only [v,comp_apply,h.start,h.stop]
  have c : AnalyticAt ℝ v 0 := (s.1 _ (mem_univ _)).comp (h.reg 0)
  let g := q ∘ v
  have j : AnalyticAt ℝ g 0 := (show AnalyticAt ℝ q (v 0) by rwa [e]).comp c
  have u : g 0 = 1 := by rw [show g 0 = q (v 0) by rfl,e,k]
  have m : v =ᶠ[𝓝 0] b₁ ∘ g :=
    (c.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (v 0), b₁ (q y) = y by rwa [e])).mono
      (fun _ z => z.symm)
  refine ⟨g,j,u,?_,m.symm⟩
  have y : HasDerivAt v (deriv b₁ 1) 0 := by
    have w := ((s.1 _ (mem_univ _)).differentiableAt.hasDerivAt.comp 0
      (h.reg 0).differentiableAt.hasDerivAt)
    rw [h.start] at w
    rw [h.matchSlope]
    exact w
  have w := (h.reg _).differentiableAt.hasDerivAt.comp 0 j.differentiableAt.hasDerivAt
  have f := y.unique (w.congr_of_eventuallyEq m)
  rw [u] at f
  have n := (h.pos 1 ⟨zero_le_one,le_rfl⟩).ne'
  have d : deriv g 0 = 1 := mul_left_cancel₀ n (by rwa [mul_one,eq_comm])
  rw [← d]
  exact j.differentiableAt.hasDerivAt
end Herman
end
end ANNS.ChapterIII.Dynamics
