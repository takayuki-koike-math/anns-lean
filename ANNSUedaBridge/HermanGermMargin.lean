module

public import ANNSUedaBridge.HermanGermPath

/-! # ANNS III.3.11. The path is increasing on a neighborhood of the unit interval. -/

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
theorem EndpointPath.margin (h : EndpointPath T b₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y : ℝ, |y-x| < r → 0 < deriv b₁ y := by
  have c : Continuous (deriv b₁) := continuous_iff_continuousAt.mpr
    fun x => (h.reg x).deriv.continuousAt
  obtain ⟨r,p,u⟩ := isCompact_Icc.exists_thickening_subset_open (isOpen_lt continuous_const c)
    (show Icc (0:ℝ) 1 ⊆ {y | 0 < deriv b₁ y} from fun x i => h.pos x i)
  exact ⟨r,p,fun x i y a => u (mem_thickening_iff.mpr ⟨x,i,by rwa [Real.dist_eq]⟩)⟩

theorem EndpointPath.inverse (h : EndpointPath T b₁) :
    ∃ q : ℝ → ℝ, AnalyticAt ℝ q (b₁ 1) ∧ q (b₁ 1) = 1 ∧
      ∀ᶠ y in 𝓝 (b₁ 1), b₁ (q y) = y := by
  have p := (h.pos 1 ⟨zero_le_one,le_rfl⟩).ne'
  have a := h.reg 1
  exact ⟨a.hasStrictDerivAt.localInverse b₁ _ _ p,a.analyticAt_localInverse p,
    (a.hasStrictDerivAt.eventually_left_inverse p).self_of_nhds,
    a.hasStrictDerivAt.eventually_right_inverse p⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
