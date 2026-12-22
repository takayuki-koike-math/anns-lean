module

public import ANNSUedaBridge.WeldingBranch

/-! # ANNS III.3.11. Nonzero derivative of a locally injective holomorphic function. -/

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

theorem univalent_deriv (h : AnalyticAt ℂ f x) (m : U ∈ 𝓝 x) (p : InjOn f U) :
    deriv f x ≠ 0 := by
  let G (z : ℂ) := f (x+z)-f x
  let V := (fun z : ℂ => x+z) ⁻¹' U
  have v : V ∈ 𝓝 (0:ℂ) :=
    (continuous_const.add continuous_id : Continuous (fun z => x+z)).continuousAt
      (show U ∈ 𝓝 (x+0) by rwa [add_zero])
  have b : InjOn G V := by
    intro y hy z hz e
    exact add_left_cancel (p hy hz (sub_left_inj.mp e))
  have q : G 0 = 0 := by simp [G]
  have j : Fixed G := by
    refine ⟨?_,q,?_⟩
    · have a : AnalyticAt ℂ f (x+0) := by rwa [add_zero]
      exact (a.comp (f:=fun z : ℂ => x+z) (analyticAt_const.add analyticAt_id)).sub
        analyticAt_const
    intro e
    have s : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
    have c : ∀ᶠ z in 𝓝[≠] 0, z ∈ V := mem_nhdsWithin_of_mem_nhds v
    obtain ⟨y,a,w,t⟩ := (s.and (c.and (e.filter_mono nhdsWithin_le_nhds))).exists
    exact a (b w (mem_of_mem_nhds v) (t.trans q.symm))
  have a : HasDerivAt f (deriv f x) (x+0) := by
    rw [add_zero];exact h.hasStrictDerivAt.hasDerivAt
  have u : HasDerivAt G (deriv f x) 0 := by
    simpa only [mul_one] using!
      (a.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add x)).sub_const (f x)
  rw [← u.deriv]
  exact noncritical_zero j v b

end Welding
end
end ANNS.ChapterIII.Dynamics
