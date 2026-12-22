module

public import ANNSUedaBridge.TubeLimit

/-! # ANNS IV.1.38. Compactness and cofinality for the shrinking patches. -/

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
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)
namespace Shrinking
variable {p : X}

namespace Tube
variable (T : Tube C)

variable [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] [T2Space X]

theorem eventually_inside (hu : C ⊆ U) : ∀ᶠ n in atTop,T.patch n ≤ U := by
  let F (n : ℕ) := closure (T.patch n : Set X)
  have hd : Antitone F := fun _ _ h => closure_mono (T.antitone h)
  have he : Disjoint (T.carrier ∩ (U : Set X)ᶜ) (⋂ n,F n) :=
    disjoint_left.mpr fun _ hx hy => hx.2 (hu (T.limit_subset hy))
  obtain ⟨n,hn⟩ := (T.compact.inter_right U.isOpen.isClosed_compl).elim_directed_family_closed
    F (fun _ => isClosed_closure) he hd.directed_ge
  filter_upwards [eventually_ge_atTop n] with m hm
  intro x hx
  exact by_contradiction fun hy => disjoint_left.mp hn ⟨T.subset _ hx,hy⟩
    (hd hm (subset_closure hx))

end Tube
end Shrinking

end
end ANNS.ChapterIV.JetTopology
