module

public import ANNSUedaBridge.NewtonStep

/-! # ANNS III.3.13(i). A geometric schedule of losses with an exact error budget. -/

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
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

def radius (d : ℝ) := 1/2 + 10*d
def target (N : ℕ) (d : ℝ) := d^(N+2) / (factor N * 2^(N+2))

theorem half_radius (d : ℝ) : radius d - 5*d = radius (d/2) := by unfold radius; ring

theorem target_pos (N : ℕ) (hd : 0 < d) : 0 < target N d := by
  have h := factor_pos N
  unfold target
  positivity

theorem loss_target (N : ℕ) (hd : 0 < d) :
    loss N d * target N d = d / 2^(N+2) := by
  have h := factor_pos N
  unfold loss target
  rw [pow_succ d (N+1)]
  field_simp

theorem next (N : ℕ) (hd : 0 < d) :
    loss N d * target N d / d * target N d = target N (d/2) := by
  rw [loss_target N hd]
  unfold target
  rw [div_pow]
  field_simp

theorem loss_small (N : ℕ) (hd : 0 < d) :
    loss N d * target N d ≤ d/2 := by
  rw [loss_target N hd]
  exact div_le_div_of_nonneg_left hd.le (by norm_num)
    (show (2:ℝ) ≤ 2^(N+2) from le_self_pow₀ (by norm_num) (by omega))

theorem target_small (N : ℕ) (hd : 0 < d) (hd' : d ≤ 1) : target N d ≤ d/2 := by
  have hf : 1 ≤ factor N := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have h : 1 ≤ loss N d :=
    (one_le_div (by positivity)).mpr ((pow_le_one₀ hd.le hd').trans hf)
  exact (le_mul_of_one_le_left (target_pos N hd).le h).trans (loss_small N hd)

theorem Arithmetic.advance (a : Arithmetic μ N)
    (hd : 0 < d) (hd' : d ≤ 1/64) (b : Rotation μ f (radius d) (target N d)) :
    ∃ u, Near u (radius d-3*d) d (loss N d * target N d) ∧
      Rotation μ (moved f u (radius d-3*d)) (radius (d/2)) (target N (d/2)) := by
  have h := a.step b hd (by unfold radius; linarith) (by unfold radius; linarith)
    ((target_small N hd (by linarith)).trans (half_le_self hd.le)) (loss_small N hd)
  rwa [half_radius,next N hd] at h

end Newton
end
end ANNS.ChapterIII.Dynamics
