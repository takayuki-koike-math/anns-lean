module

public import ANNSUedaBridge.DynamicsLogWindow

/-! # ANNS III.3.8. Holomorphic solution of the additive equation -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


namespace Boettcher
variable {s t u : ℂ → ℂ} {b : ℂ} {r : ℝ}

theorem Window.holomorphic (W : Window f u r) (hb : ‖b‖ < 1) :
    AnalyticAt ℂ (series f u b) 0 := by
  have ht := tendstoUniformlyOn_tsum_nat (f := term f u b) (s := ball 0 r)
    (summable_geometric_of_lt_one (norm_nonneg _) hb) (fun n _ hz => W.term_bound hb n hz)
  refine (ht.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball).analyticAt
    (ball_mem_nhds _ W.pos)
  exact Eventually.of_forall fun n => DifferentiableOn.fun_sum fun i _ => W.regular i b

theorem value (h0 : f 0 = 0) (hz : u 0 = 0) (b : ℂ) : series f u b 0 = 0 := by
  simp [series,term,iterate_fixed h0,hz]

theorem Window.recursion (W : Window f u r) (hb : ‖b‖ < 1) (hz : z ∈ ball (0:ℂ) r) :
    series f u b z = b * (u z + series f u b (f z)) := by
  unfold series
  rw [(W.summable hb hz).tsum_eq_zero_add,mul_add,← tsum_mul_left]
  refine congrArg₂ (· + ·) (by simp [term]) (tsum_congr fun i => ?_)
  rw [term,term,pow_succ',mul_assoc,iterate_succ,comp_apply]

def Solves (f u s : ℂ → ℂ) (d : ℕ) : Prop :=
  AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), (d:ℂ) * s z = u z + s (f z)

theorem small (hd : 2 ≤ d) : ‖(d:ℂ)⁻¹‖ < 1 := by
  rw [norm_inv,Complex.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d from hd))

theorem solve (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (h : Attracting f)
    (hu : AnalyticAt ℂ u 0) (hz : u 0 = 0) (hd : 2 ≤ d) :
    Solves f u (series f u (d:ℂ)⁻¹) d := by
  obtain ⟨r,W⟩ := window hf h0 h hu hz
  refine ⟨W.holomorphic (small hd),value h0 hz _,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) W.pos] with z he
  rw [W.recursion (small hd) he,mul_inv_cancel_left₀
    (Nat.cast_ne_zero.mpr (show d ≠ 0 by omega))]

end Boettcher

end
end ANNS.ChapterIII.Dynamics
