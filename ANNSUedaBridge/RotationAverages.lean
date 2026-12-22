module

public import ANNSUedaBridge.SemipositiveSuspension
public import ANNS.ChapterIII.RiemannMapMontel
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # ANNS V.3.6. Bounded iterates and the normalized Cesàro averages. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
namespace Germ
variable (G : Germ) {w : ℂ} {U : Set ℂ}

/-- The orbit never leaves a bounded region of the representative of the germ. -/
def Small (w : ℂ) := w ∈ G.e.source ∧ ‖w‖ ≤ 1
def Trapped (w : ℂ) := ∀ n : ℕ, G.Small ((G.e : ℂ → ℂ)^[n] w)
def Stable := ∀ᶠ w in 𝓝 (0:ℂ), G.Trapped w

theorem trapped_zero : G.Trapped 0 := by
  intro n
  have he : (G.e : ℂ → ℂ)^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,G.fixed]
  rw [he]
  exact ⟨G.zero,by simp⟩

variable {G}
theorem Trapped.next (h : G.Trapped w) : G.Trapped (G.e w) :=
  fun n => h (n+1)

theorem Trapped.analytic (h : G.Trapped w) (n : ℕ) : AnalyticAt ℂ (G.meanSum n) w := by
  induction n generalizing w with
  | zero => exact analyticAt_const
  | succ n ih =>
    exact analyticAt_id.add (analyticAt_const.mul
      ((ih h.next).comp (G.regular _ (h 0).1)))

theorem Trapped.bound (h : G.Trapped w) (hu : ‖G.multiplier‖ = 1) (n : ℕ) :
    ‖G.meanSum n w‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp [meanSum]
  | succ n ih =>
    rw [G.mean_succ]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow,norm_inv,hu,inv_one,one_pow,one_mul,Nat.cast_succ]
    exact add_le_add ih (h n).2

variable (G)
def average (n : ℕ) (w : ℂ) := (n:ℂ)⁻¹ * G.meanSum n w

theorem average_zero (n : ℕ) : G.average n 0 = 0 := by simp [average,G.mean_zero]

theorem average_deriv {n : ℕ} (hn : n ≠ 0) : deriv (G.average n) 0 = 1 :=
  ((G.mean_deriv n).const_mul (n:ℂ)⁻¹).deriv.trans
    (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn))

theorem average_bound (h : G.Trapped w) (hu : ‖G.multiplier‖ = 1) (n : ℕ) :
    ‖G.average n w‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [average,hn]
  rw [average,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_one]
  exact h.bound hu n

end Germ

end
end ANNS.ChapterIV.Suspension
