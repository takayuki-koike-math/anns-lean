module

public import ANNSUedaBridge.CompactHull

/-! # ANNS IV.1.38. Holomorphic separation at the boundary implies Steinness in a chart. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)
namespace Shrinking
variable {p : X}

/-- A holomorphic defining function on the chart is an actual global section. -/
def sectionOf (U : Opens X) (g : X → ℂ) (hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g U) :
    (Center.functions (U : Set X)).Global := by
  let r : Representative (E := ℂ × ℂ) (U : Set X) ⊤ :=
    ⟨U,U.isOpen,fun q => q.val.property,g,hg⟩
  exact representativeSection r 0

theorem stein_of_boundary (h : (U : Set X) ⊆ (chartAt (ℂ × ℂ) p).source)
    (hc : IsCompact (closure (U : Set X)))
    (sep : ∀ x ∈ closure (U : Set X),x ∉ U →
      ∃ g : X → ℂ,ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g U ∧ ContinuousAt g x ∧
        ∀ y ∈ U,‖g y‖ < ‖g x‖) :
    Panels.Stein U := by
  apply (presentation h).stein
  apply compact_hull _ hc
  intro x hx hn
  obtain ⟨g,hg,hx',he⟩ := sep x hx hn
  exact ⟨g,sectionOf U g hg,hx',fun y => ⟨rfl,he y y.property⟩⟩

end Shrinking

end
end ANNS.ChapterIV.JetTopology
