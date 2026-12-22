module

public import ANNSUedaBridge.WeldingReflection

/-! # ANNS III.3.11. Composition on the exterior side of a collar. -/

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

def Outward (g : ℂ → ℂ) : Prop :=
  ∀ x ∈ rim, ∀ᶠ z in 𝓝 x, z ∈ outside → g z ∈ outside

theorem Outward.comp (p : Outward f) (q : Outward g) (t : MapsTo g rim rim)
    (u : ∀ x ∈ rim, ContinuousAt g x) : Outward (f ∘ g) := by
  intro x hx
  filter_upwards [q x hx,(u x hx).eventually (p _ (t hx))] with y a b hy
  exact b (a hy)

theorem Outer.comp (p : Outer f) (q : Outer g) (t : MapsTo g rim rim)
    (r : Outward g) (u : ∀ x ∈ rim, ContinuousAt g x) : Outer (f ∘ g) := by
  intro x hx
  filter_upwards [q x hx,(u x hx).eventually (p _ (t hx)),(r x hx).eventually_nhds]
    with y a b c hy
  exact within_comp (b (c.self_of_nhds hy)) (a hy) (eventually_nhdsWithin_iff.mpr c)

theorem analytic_outer (p : AnalyticOnNhd ℂ f rim) : Outer f := by
  intro x hx
  filter_upwards [(p _ hx).eventually_analyticAt] with y hy _
  exact hy.differentiableAt.differentiableWithinAt

theorem Maximal.no_outer_match (h : Maximal f) (p : DifferentiableOn ℂ f inside)
    (q : Outer g) (r : AnalyticOnNhd ℂ k rim) (t : MapsTo k rim rim)
    (s : Outward k) (e : EqOn f (g ∘ k) rim) : False :=
  h.no_welding p (q.comp (analytic_outer r) t s (fun x hx => (r x hx).continuousAt)) e

end Welding
end
end ANNS.ChapterIII.Dynamics
