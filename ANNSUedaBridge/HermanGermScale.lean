module

public import ANNSUedaBridge.HermanGermReflect

/-! # ANNS III.3.11. Vanishing derivative gives arbitrarily small rescaled edges. -/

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
def germScale (δ : ℝ) (F : ℂ → ℂ) (z : ℂ) := F (δ*z)/δ

theorem germScale_mirror (k : ∀ z, F (conj z) = conj (F z)) (δ d : ℝ) :
    WallReal d (germScale δ F) := by
  intro z _ _
  rw [germScale,germScale,map_div₀,conj_ofReal,← k,map_mul,conj_ofReal]

theorem flat_eventually (h : AnalyticAt ℂ F 0) (e : F 0 = 0) (p : HasDerivAt F 0 0)
    (s : 0 < M) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ, ‖w‖ < r →
      AnalyticAt ℂ F w ∧ ‖F w‖ ≤ M * ‖w‖ := by
  have v : ∀ᶠ w : ℂ in 𝓝 0, ‖F w‖ ≤ M * ‖w‖ := by
    simpa [e] using p.isLittleO.def s
  obtain ⟨r,a,b⟩ := Metric.eventually_nhds_iff_ball.mp (h.eventually_analyticAt.and v)
  exact ⟨r,a,fun w l => b w (mem_ball_zero_iff.mpr l)⟩

theorem germScale_le (p : 0 < δ) (a : ‖F (δ*z)‖ ≤ M * ‖(δ:ℂ)*z‖) :
    ‖germScale δ F z‖ ≤ M*‖z‖ := by
  rw [germScale,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos p,div_le_iff₀ p]
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos p] at a
  exact a.trans_eq (by ring)
end Herman
end
end ANNS.ChapterIII.Dynamics
