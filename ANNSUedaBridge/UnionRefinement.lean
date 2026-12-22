module

public import ANNSUedaBridge.PanelUnion

/-! # ANNS IV.1.41. Restriction to a smaller union preserves the represented class. -/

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
variable {D E : Panels C}

namespace Refines
variable (r : Refines E D)

omit [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem union_le (r : Refines E D) : E.whole ≤ D.whole :=
  iSup_le fun i => (r.le i).trans (D.patch_le _)

def along (r : Refines E D) (Y : Set X) (h : Y ⊆ E.whole) :
    Refines (E.along Y h) (D.along Y (h.trans r.union_le)) :=
  ⟨r.index,r.le⟩

theorem pull_whole (u : D.cycles) :
    E.onWhole (r.pull u) =
      (D.along E.whole r.union_le).toGerm (onSet u E.whole r.union_le) :=
  (r.along E.whole le_rfl).pull_class (onSet u E.whole r.union_le)

theorem pull_chain {F : Panels C} (s : Refines F E) (u : D.cycles) :
    s.pull (r.pull u) = (show Refines F D from
      ⟨r.index ∘ s.index,fun i => (s.le i).trans (r.le _)⟩).pull u := rfl

end Refines
end Panels

end
end ANNS.ChapterIV.JetTopology
