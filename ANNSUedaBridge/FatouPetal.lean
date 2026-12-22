module

public import ANNSUedaBridge.ParabolicTranslation

/-! # ANNS III.3.16. Attracting petals and injective solutions of Abel's equation. -/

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

variable {F G f g u v b : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

/-- We also retain the local holomorphy and forward invariance of the domain. -/
structure Petal (F : ℂ → ℂ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  connected : IsConnected U
  boundary : (0:ℂ) ∈ frontier U
  hol : AnalyticOnNhd ℂ F U
  maps : MapsTo F U U
  limit : ∀ z ∈ U, Tendsto (fun n : ℕ => F^[n] z) atTop (𝓝 0)

/-- Abel's equation, including injectivity on the entire petal. -/
structure Coordinate (F : ℂ → ℂ) (U : Set ℂ) (Φ : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ Φ U
  inj : InjOn Φ U
  step : ∀ w ∈ U, Φ (F w) = Φ w + 1

def Half (R : ℝ) : Set ℂ := {z | R < z.re}

theorem half_open (R : ℝ) : IsOpen (Half R) := isOpen_lt continuous_const Complex.continuous_re

theorem half_convex (R : ℝ) : Convex ℝ (Half R) := convex_halfSpace_re_gt R

theorem half_nonempty (R : ℝ) : (Half R).Nonempty :=
  ⟨((R+1:ℝ):ℂ),by simp [Half]⟩

theorem half_ne (hR : 0 ≤ R) (hz : z ∈ Half R) : z ≠ 0 := by
  intro e
  exact (hR.trans_lt hz).ne (by rw [e,Complex.zero_re])

theorem half_norm (hz : z ∈ Half R) : R < ‖z‖ := lt_of_lt_of_le hz z.re_le_norm

theorem half_lower (h : R ≤ r) : Half r ⊆ Half R := fun _ hz => lt_of_le_of_lt h hz

theorem Coordinate.iterate (h : Coordinate F U Φ) (u : MapsTo F U U)
    (hz : z ∈ U) (n : ℕ) : Φ (F^[n] z) = Φ z + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',h.step _ (u.iterate n hz),ih,Nat.cast_succ,add_assoc]

theorem Coordinate.injective (h : Coordinate F U Φ) : InjOn F U := by
  intro x hx y hy e
  exact h.inj hx hy (add_right_cancel ((h.step _ hx).symm.trans
    ((congrArg Φ e).trans (h.step _ hy))))

end Fatou
end
end ANNS.ChapterIII.Dynamics
