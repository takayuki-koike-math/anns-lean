module

public import ANNSUedaBridge.HermanWallDerivative
public import ANNS.ChapterIII.CircleComplexify

/-! # ANNS III.3.11. Complexify a flat real germ with reflection symmetry. -/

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
theorem flat_real_germ (h : AnalyticAt ℝ b₁ 0) (e : b₁ 0 = 0)
    (p : HasDerivAt b₁ 0 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧ HasDerivAt F 0 0 ∧
      (∀ z, F (conj z) = conj (F z)) ∧ ∀ᶠ x : ℝ in 𝓝 0, F x = b₁ x := by
  obtain ⟨G,a,t⟩ := Collar.extend_real h
  rw [ofReal_zero] at a
  let F (z : ℂ) := (G z + conj (G (conj z)))/2
  have j : AnalyticAt ℂ (imageConj G) 0 := flip_reg (by simpa using a)
  have c : AnalyticAt ℂ F 0 := (a.add j).div_const
  have u : ∀ᶠ x : ℝ in 𝓝 0, F x = b₁ x := by
    filter_upwards [t] with x k
    unfold F
    rw [conj_ofReal,k,conj_ofReal]
    ring
  refine ⟨F,c,by simpa [e] using u.self_of_nhds,?_,?_,u⟩
  · have d := c.differentiableAt.hasDerivAt
    have q : HasDerivAt F (deriv F 0) ((0:ℝ):ℂ) := by simpa using d
    have l := q.comp_ofReal.unique (p.ofReal_comp.congr_of_eventuallyEq u)
    rw [ofReal_zero] at l
    rwa [l] at d
  intro z
  simp only [F,map_div₀,map_add,map_ofNat,starRingEnd_self_apply]
  rw [add_comm]
end Herman
end
end ANNS.ChapterIII.Dynamics
