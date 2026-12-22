module

public import ANNS.ChapterIII.GrauertStrips
public import ANNS.ChapterIII.ManifoldIdentity

/-! # ANNS III.2.190. Holomorphic functions are constant on each irrational three-torus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}

variable {f : T → ℂ}

theorem pair_holo (z w : ℂ) : AnalyticAt ℂ (pair z) w := by
  apply (analyticAt_pi_iff (f:=fun i u => pair z u i)).mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_id

theorem pair_holo' (z w : ℂ) : AnalyticAt ℂ (fun u => pair u w) z := by
  apply (analyticAt_pi_iff (f:=fun i u => pair u w i)).mpr
  intro i
  fin_cases i
  · exact analyticAt_id
  · exact analyticAt_const

theorem leaf_maximum {z w : ℂ}
    (h : ∀ x ∈ level z.re, (torusAtlas θ).Good f x)
    (m : IsMaxOn (norm ∘ f) (level z.re) (leaf θ z w)) :
    ∀ u, f (leaf θ z u) = f (leaf θ z w) := by
  have t : AnalyticOnNhd ℂ (f ∘ leaf θ z) univ := by
    intro p _
    have k := (good_iff θ f (pair z p)).mp (h _ (leaf_zero θ z p))
    exact k.comp (pair_holo z p)
  have e : IsLocalMax (norm ∘ (f ∘ leaf θ z)) w :=
    Filter.Eventually.of_forall fun q => m (leaf_zero θ z q)
  have b := Complex.eventually_eq_of_isLocalMax_norm
    (Filter.Eventually.of_forall fun q => (t q trivial).differentiableAt) e
  exact fun u => t.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ w) b (mem_univ u)

theorem level_constant (i : Irrational θ)
    (h : ∀ x ∈ level c, (torusAtlas θ).Good f x) :
    ∃ v : ℂ, ∀ x ∈ level c, f x = v := by
  have k : ContinuousOn f (level c) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  have r : (level c).Nonempty := ⟨leaf θ c 0,leaf_zero θ c 0⟩
  obtain ⟨x,j,m⟩ := (level_compact c).exists_isMaxOn r k.norm
  obtain ⟨z,rfl,rfl⟩ := lift_level θ j
  have hz : pair (z 0) (z 1) = z := by ext j;fin_cases j <;> rfl
  have hw : leaf θ (z 0) (z 1) = πθ θ z := congrArg (πθ θ) hz
  rw [← hw] at m
  have t : f '' range (leaf θ (z 0)) ⊆ {f (leaf θ (z 0) (z 1))} := by
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact leaf_maximum h m w
  refine ⟨f (leaf θ (z 0) (z 1)),fun y hy => ?_⟩
  have hc := (h y hy).continuousAt
  rw [← dense i (z 0)] at hy
  exact closure_minimal t isClosed_singleton (mem_closure_image hc hy)

end ANNS.ChapterIII.GrauertTorus
