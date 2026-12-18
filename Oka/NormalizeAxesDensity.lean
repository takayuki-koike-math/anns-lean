module

public import Oka.NormalizeAxesSpace

/-! Density of the inverse image of the regular part on each separated component. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℂ E] [NormedSpace ℂ F]

namespace TwoAxes

/-- Geometric regular points of the crossing, viewed on the separated space. -/
def ordinary : Set (separated E F) :=
  {z | z.val.1 ∈ Third.smooth (Crossing.axes E F)}

variable [Nontrivial E] [Nontrivial F]

omit [Nontrivial F] in
theorem left_dense (x : E) : left E F x ∈ closure (ordinary E F) := by
  by_cases e : x = 0
  · subst x
    rw [mem_closure_iff_frequently]
    intro h
    obtain ⟨v,hv,h0⟩ := ((((left_cont E F).tendsto 0).eventually h).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : E)}ᶜ)) |>.and self_mem_nhdsWithin).exists
    exact hv (Crossing.left_smooth E F v h0)
  exact subset_closure (show left E F x ∈ ordinary E F from Crossing.left_smooth E F x e)

omit [Nontrivial E] in
theorem right_dense (y : F) : right E F y ∈ closure (ordinary E F) := by
  by_cases e : y = 0
  · subst y
    rw [mem_closure_iff_frequently]
    intro h
    obtain ⟨v,hv,h0⟩ := ((((right_cont E F).tendsto 0).eventually h).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : F)}ᶜ)) |>.and self_mem_nhdsWithin).exists
    exact hv (Crossing.right_smooth E F v h0)
  exact subset_closure (show right E F y ∈ ordinary E F from Crossing.right_smooth E F y e)

theorem dense : Dense (ordinary E F) := by
  intro z
  rcases split_cases E F z with e|e
  · exact e ▸ left_dense E F _
  exact e ▸ right_dense E F _

end TwoAxes
end Oka.Grauert.Normalize
