module

public import ANNSUedaBridge.WeldingSeamLimit

/-! # ANNS III.3.11. Vanishing jumps suffice for the horizontal boundary integrals. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

def track (x y : ℝ) : ℂ := x + y * I
@[simp] theorem track_im (p q : ℝ) : (track p q).im = q := by simp [track]

theorem track_tendsto (p : ℝ) :
    Tendsto (track p) (𝓝 0) (𝓝 (p:ℂ)) := by
  have v : Continuous (track p) := by unfold track; fun_prop
  simpa [track] using v.tendsto 0

def NoJump (F : ℂ → ℂ) (p : ℝ) : Prop :=
  Tendsto (fun t => F (track p t) - F (track p (-t))) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem continuous_track (a : ∀ z : ℂ, z.im ≠ 0 → ContinuousAt F z) (h : t ≠ 0) :
    Continuous (fun u : ℝ => F (track u t)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (a (track x t) (by simpa using h)).comp
    (f:=fun u => track u t) (by unfold track;fun_prop)

theorem horizontal_limit (hr : 0 < r)
    (a : ∀ z : ℂ, z.im ≠ 0 → ContinuousAt F z)
    (b : ∀ z, ‖F z‖ ≤ B) (j : ∀ p, NoJump F p) :
    Tendsto (fun t => lineIntegral F r t - lineIntegral F r (-t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let v := fun t p => F (track p t) - F (track p (-t))
  let μ := (volume : Measure ℝ).restrict (Ioc (-r) r)
  have i : Integrable (fun _ => B + B) μ := integrable_const _
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have l : Tendsto (fun t => ∫ p, v t p ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ _p, (0:ℂ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B+B) _ _ i
    · exact ae_of_all _ j
    · filter_upwards [ht] with t w
      exact ((continuous_track a w.ne').sub
        (continuous_track a (neg_ne_zero.mpr w.ne'))).aestronglyMeasurable
    filter_upwards with t
    exact ae_of_all _ fun p => (norm_sub_le _ _).trans (add_le_add (b _) (b _))
  rw [integral_zero] at l
  apply l.congr'
  filter_upwards [ht] with t w
  unfold lineIntegral v μ
  rw [intervalIntegral.integral_of_le (neg_le_self hr.le),
    intervalIntegral.integral_of_le (neg_le_self hr.le),
    integral_sub (continuous_track a w.ne').integrableOn_Ioc
      (continuous_track a (neg_ne_zero.mpr w.ne')).integrableOn_Ioc]
  rfl

end Welding
end
end ANNS.ChapterIII.Dynamics
