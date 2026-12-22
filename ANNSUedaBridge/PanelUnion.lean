module

public import ANNSUedaBridge.OpenBoundaries

/-! # ANNS IV.1.41. Degree one comparison on the full union, including its kernel. -/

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

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
open scoped Panels Functions
variable (D : Panels C)

def whole : Opens X := iSup D.patch

omit [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem patch_le (i : Fin D.size) : D.patch i ≤ D.whole :=
  le_iSup D.patch i

omit [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem contains : C ⊆ D.whole := fun _ h => Opens.mem_iSup.mpr (D.covers _ h)

/-- The same cocycle over the whole open union. -/
def onWhole : D.cycles →ₗ[ℂ] (convergent (D.whole : Set X)).HOne :=
  (D.along D.whole le_rfl).toGerm

theorem onWhole_zero (u : D.cycles) :
    D.onWhole u = 0 ↔ ∃ b,D.boundary b = u :=
  (D.along D.whole le_rfl).boundary_iff D.patch_le (onSet u D.whole le_rfl)

theorem ker_onWhole : D.onWhole.ker = D.boundary.toLinearMap.range := by
  ext u
  exact D.onWhole_zero u

theorem zero_of_whole {u : D.cycles} (h : D.onWhole u = 0) : D.toGerm u = 0 := by
  obtain ⟨b,rfl⟩ := (D.onWhole_zero u).mp h
  exact D.boundary_zero b

end Panels

end
end ANNS.ChapterIV.JetTopology
