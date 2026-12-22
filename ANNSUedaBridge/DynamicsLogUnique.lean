module

public import ANNSUedaBridge.DynamicsLogCoordinate

/-! # ANNS III.3.8. Uniqueness on the contracting disc -/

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

theorem homogeneous_zero (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (h : Attracting f)
    (hs : AnalyticAt ℂ s 0) (hz : s 0 = 0) (hb : ‖b‖ < 1)
    (e : ∀ᶠ z in 𝓝 (0:ℂ), s z = b * s (f z)) :
    ∀ᶠ z in 𝓝 (0:ℂ), s z = 0 := by
  obtain ⟨q,hq,h1⟩ := exists_between h
  obtain ⟨r,hr,u,_,v⟩ := contraction_disc hf h0 hq e
  have p := (norm_nonneg _).trans hq.le
  filter_upwards [ball_mem_nhds (0:ℂ) hr,attracted hf h0 h] with z hzr ht
  have hi : ∀ n : ℕ, b^n * s (f^[n] z) = s z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have k : s (f^[n] z) = b * s (f (f^[n] z)) := u (iterates_small p h1 v hzr n).1
      rw [iterate_succ',comp_apply,pow_succ,mul_assoc,← k,ih]
  have lim := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hb).mul
    (hs.continuousAt.tendsto.comp ht)
  simp only [comp_apply,hi,hz,mul_zero] at lim
  exact tendsto_nhds_unique tendsto_const_nhds lim

theorem unique (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (h : Attracting f)
    (hd : 2 ≤ d) (v : Solves f u s d) (w : Solves f u t d) : s =ᶠ[𝓝 0] t := by
  have b : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), s z - t z = (d:ℂ)⁻¹ * (s (f z) - t (f z)) := by
    filter_upwards [v.2.2,w.2.2] with z hv hw
    apply mul_left_cancel₀ b
    rw [mul_sub,hv,hw,mul_inv_cancel_left₀ b,add_sub_add_left_eq_sub]
  exact (homogeneous_zero hf h0 h (v.1.sub w.1)
    (by simp [v.2.1,w.2.1]) (small hd) hh).mono fun _ e => sub_eq_zero.mp e

end Boettcher

end
end ANNS.ChapterIII.Dynamics
