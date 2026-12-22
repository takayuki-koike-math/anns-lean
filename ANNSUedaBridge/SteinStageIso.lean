module

public import ANNSUedaBridge.RealizeTrace
public import ANNSUedaBridge.SteinTwoStage

/-! # ANNS IV.1.39–41. Leray comparison on open unions in degree one. -/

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

open Functions Panels
open scoped Panels Functions

namespace Panels
variable (D : Panels C)

/-- The first Čech comparison is surjective if the cover consists of opens
with zero first cohomology. Intersections need not be acyclic. -/
theorem surjective_open (h : ∀ i,(D.patch i : Set X) ⊆ C)
    (ha : ∀ i,AcyclicOne (D.patch i)) : Surjective D.toGerm := by
  intro z
  obtain ⟨I,T,c,rfl⟩ := Cycle.represents z
  let b (i : Fin D.size) := Classical.choice (Slice.solve c (h i) (ha i) (D.trace i)
    (fun _ => Iff.rfl))
  let d := Cycle.Solution.changeCover D.total b
  exact ⟨D.realizeTrace h d,(D.trace_class h d).trans (Cycle.Solution.same D.total b)⟩

theorem comparison_bijective (ha : ∀ i,AcyclicOne (D.patch i)) :
    Bijective D.comparison := by
  refine ⟨D.comparison_injective,?_⟩
  intro z
  obtain ⟨u,hu⟩ := (D.along D.whole le_rfl).surjective_open D.patch_le ha z
  exact ⟨D.toCohom u,hu⟩

def comparisonIso (ha : ∀ i,AcyclicOne (D.patch i)) :
    D.Cohom ≃ₗ[ℂ] (convergent (D.whole : Set X)).HOne :=
  LinearEquiv.ofBijective D.comparison (D.comparison_bijective ha)

end Panels

namespace Shrinking.SteinSequence
variable [T2Space X] (S : SteinSequence C)

/-- The actual first derived cohomology on the open union of a Stein stage. -/
def stageIso (n : ℕ) :
    (S.panels n).Cohom ≃ₗ[ℂ] (convergent ((S.panels n).whole : Set X)).HOne :=
  (S.panels n).comparisonIso (fun i => acyclic_of_stein (U:=(S.panels n).patch i) (S.stein n i))

theorem stageIso_apply (v : (S.panels n).cycles) :
    S.stageIso n ((S.panels n).toCohom v) = (S.panels n).onWhole v := rfl

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
