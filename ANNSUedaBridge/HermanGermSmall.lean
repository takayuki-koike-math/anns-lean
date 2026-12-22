module

public import ANNSUedaBridge.HermanGermSeam

/-! # ANNS III.3.11. A real coordinate change arbitrarily close to the identity. -/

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
theorem flat_chart (h : AnalyticAt ℝ b₁ 0) (e : b₁ 0 = 0) (p : HasDerivAt b₁ 0 0)
    (l : 0 < r) :
    ∃ k : ℝ → ℝ, (∀ x : ℝ, |k x - x| < r) ∧
      (∀ x ∈ Icc (0:ℝ) 1, AnalyticAt ℝ k x ∧ 0 < deriv k x) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), k (x+1) = k x + 1 + b₁ (k x)) := by
  obtain ⟨F,a,b,c,m,t⟩ := flat_real_germ h e p
  obtain ⟨R,v,q⟩ := Metric.eventually_nhds_iff_ball.mp t
  obtain ⟨M,n,_,w⟩ := universal_welding
  have o : ∀ᶠ y : ℝ in 𝓝[>] 0, y < min r (min R 1) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨δ,j,u,d⟩ := ((germScale_edge a b c n).and
    (eventually_mem_nhdsWithin.and o)).exists
  change 0 < δ at u
  change δ < min r (min R 1) at d
  obtain ⟨d₁,d₂⟩ := lt_min_iff.mp d
  obtain ⟨d₃,d₄⟩ := lt_min_iff.mp d₂
  obtain ⟨J,y⟩ := w δ⁻¹ 5 _ (one_le_inv₀ u |>.mpr d₄.le) le_rfl j (germScale_mirror m _ _)
  refine ⟨_,fun x => (y.germ_near u x).trans_lt (by linarith),fun _ i => y.germ_reg u i,?_⟩
  filter_upwards [Ioo_mem_nhds (show -δ/16 < 0 by linarith)
    (show 0 < δ/16 by positivity)] with x i
  have g : |x| < δ/16 := abs_lt.mpr (by constructor <;> linarith [i.1,i.2])
  have f : germAxis δ J x ∈ ball 0 R := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs]
    exact abs_lt.mpr (by constructor <;> linarith [abs_le.mp (y.germ_near u x),i.1,i.2])
  rw [y.germ_seam u g,q _ f,ofReal_re]
end Herman
end
end ANNS.ChapterIII.Dynamics
