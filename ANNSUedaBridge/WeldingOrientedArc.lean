module

public import ANNSUedaBridge.WeldingCRDerivative

/-! # ANNS III.3.11. Orienting a smooth parametrization with exterior on the left. -/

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

def orientedArc (f : ℂ → ℂ) (x : ℂ) (t : ℝ) := f (plot x (-t))

theorem Loop.smooth_arc (p : Loop f) (hx : x ∈ rim) : ContDiff ℝ ∞ (orientedArc f x) := by
  have c : ContDiff ℝ ∞ (f ∘ plot x) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have u : ContDiffAt ℝ ∞ (f ∘ plot (plot x t)) (t - t) := by
      rw [sub_self];exact p.curve _ (plot_mem hx t)
    have e : f ∘ plot x = (f ∘ plot (plot x t)) ∘ fun s => s - t := by
      ext1 s
      simp only [comp_apply,plot,← mul_assoc,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
        sub_add_cancel]
    rw [e]
    exact u.comp (f:=fun s => s - t) _ (contDiffAt_id.sub contDiffAt_const)
  exact c.comp contDiff_id.neg

theorem Loop.arc_velocity (p : Loop f) (hx : x ∈ rim) :
    HasDerivAt (orientedArc f x) (-velocity f x) 0 := by
  have h := (p.curve x hx).differentiableAt (by simp)
  have b : HasDerivAt (f ∘ plot x) (velocity f x) (-(0:ℝ)) := by
    rw [neg_zero];exact h.hasDerivAt
  simpa using! b.scomp 0 (hasDerivAt_id' (0:ℝ)).neg

theorem Loop.arc_near (p : Loop f) (hx : x ∈ rim) {T : Set ℝ} (a : T ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝[edge f] (f x), ∃ t ∈ T, orientedArc f x t = y := by
  have k := (inverse_cont rim_compact p.immersion.diff.continuousOn p.inj _
    (mem_image_of_mem f hx)).tendsto_nhdsWithin (inverse_maps p.inj)
  rw [inverse_at p.inj hx] at k
  have v := ((phase_limit hx).comp (k.mono_right nhdsWithin_le_nhds)).neg
  rw [neg_zero] at v
  filter_upwards [v.eventually a,self_mem_nhdsWithin] with y j hy
  refine ⟨-phase x (inverseTrace f rim y),j,?_⟩
  rw [orientedArc,neg_neg,plot_phase hx (inverse_maps p.inj hy),inverse_right p.inj hy]

end Welding
end
end ANNS.ChapterIII.Dynamics
