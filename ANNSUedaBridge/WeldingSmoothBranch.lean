module

public import ANNSUedaBridge.WeldingTraceRange

/-! # ANNS III.3.11. Angular immersion from finite order inverse branches. -/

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

def SmoothBranch (G : ℂ → ℂ) (y : ℂ) : Prop :=
  ∀ n : ℕ, ∃ L F : ℂ → ℂ, ContDiffAt ℝ (n + 1 : ℕ) L y ∧ ContDiffAt ℝ (n + 1 : ℕ) F (L y) ∧
      (∀ᶠ z in 𝓝 y, F (L z) = z) ∧ G =ᶠ[𝓝[outside] y] L

theorem plot_limit (hy : y ∈ rim) : Tendsto (plot y) (𝓝 0) (𝓝[outside] y) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using (plot_deriv y).continuousAt.tendsto,
    Eventually.of_forall fun _ => rim_out (plot_mem hy _)⟩

theorem SmoothBranch.angular (v : SmoothBranch G y) (hy : y ∈ rim) :
    ContDiffAt ℝ ∞ (G ∘ plot y) 0 := by
  rw [contDiffAt_infty]
  intro n
  obtain ⟨L,F,c,_,_,e⟩ := v n
  have h := c.of_le (m:=(n : WithTop ℕ∞)) (by exact_mod_cast n.le_succ)
  have m : ContDiffAt ℝ n (L ∘ plot y) 0 := by
    apply ContDiffAt.comp _ _ ((plot_smooth y).contDiffAt.of_le (by simp))
    rwa [plot_zero]
  exact m.congr_of_eventuallyEq (e.comp_tendsto (plot_limit hy))

theorem SmoothBranch.regular (v : SmoothBranch G y) (hy : y ∈ rim) :
    deriv (G ∘ plot y) 0 ≠ 0 := by
  obtain ⟨L,F,_,b,i,e⟩ := v 0
  have h := (v.angular hy).differentiableAt (by simp)
  have a : G (plot y 0) = L y := by rw [plot_zero]; exact e.eq_of_nhdsWithin (rim_out hy)
  have j : DifferentiableAt ℝ F ((G ∘ plot y) 0) := by
    rw [comp_apply,a];exact b.differentiableAt (by simp)
  have u := j.hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt
  have q : F ∘ (G ∘ plot y) =ᶠ[𝓝 0] plot y := by
    filter_upwards [(plot_limit hy).eventually e,
      ((plot_limit hy).mono_right nhdsWithin_le_nhds).eventually i] with t ht wt
    rw [comp_apply,comp_apply,ht];exact wt
  intro l
  have w := (plot_deriv y).unique (u.congr_of_eventuallyEq q.symm)
  exact mul_ne_zero Complex.I_ne_zero (unit_ne hy) (by simpa only [l,map_zero] using w)

end Welding
end
end ANNS.ChapterIII.Dynamics
