module

public import ANNSUedaBridge.WeldingDomain

/-! # ANNS III.3.11. Transporting the germ equation all the way to the boundary. -/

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

theorem eq_on_closure (p : ContinuousOn f (closure V)) (q : ContinuousOn g (closure V))
    (e : EqOn f g V) : EqOn f g (closure V) := by
  intro z hz
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  have a := (p z hz).mono subset_closure
  have b := (q z hz).mono subset_closure
  have v : g =ᶠ[𝓝[V] z] f :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ t => (e t).symm)
  exact tendsto_nhds_unique a.tendsto (b.tendsto.congr' v)

theorem RotationChart.of_germ (p : DiffContOnCl ℂ f (ball 0 1))
    (w : μ ∈ rim) (o : IsOpen U) (r : MapsTo f inside U) (a : AnalyticOnNhd ℂ P U)
    (b : InjOn P U) (e : (P ∘ f) =ᶠ[𝓝 0] (f ∘ rotBy μ)) :
    RotationChart f P μ U := by
  have v := p.differentiableOn.analyticOnNhd isOpen_ball
  have c : AnalyticOnNhd ℂ (P ∘ f) (ball 0 1) :=
    fun z hz => (a _ (r (ball_inside hz))).comp (v _ hz)
  have j : AnalyticOnNhd ℂ (f ∘ rotBy μ) (ball 0 1) :=
    fun z hz => (v _ (rot_ball w hz)).comp (analyticAt_const.mul analyticAt_id)
  have l := c.eqOn_of_preconnected_of_eventuallyEq j (convex_ball _ _).isPreconnected
    (mem_ball_self zero_lt_one) e
  have q : closure (ball (0:ℂ) 1) = inside :=
    (closure_ball _ one_ne_zero).trans inside_ball.symm
  have i := p.continuousOn
  rw [q] at i
  have h : EqOn (P ∘ f) (f ∘ rotBy μ) inside := by
    apply EqOn.mono q.ge
    refine eq_on_closure ?_ ?_ l
    · rw [q]
      exact a.continuousOn.comp i r
    rw [q]
    exact i.comp (continuous_const.mul continuous_id).continuousOn (rot_inside w)
  exact ⟨w,o,r,a,b,fun _ hz => h hz⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
