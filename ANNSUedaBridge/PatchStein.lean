module

public import ANNSUedaBridge.OpenReduction
public import ANNSUedaBridge.CenterFunctions
public import Oka.SteinCoherence

/-! # ANNS IV.1.40. Cartan B on the actual patches, via the Oka structure sheaf. -/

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

namespace Panels

/-- Stein in the sense of the actual holomorphic functions on U. The
functions are the zero jets on the open center U. -/
def Stein (U : Opens X) : Prop :=
  Oka.Stein.IsStein (Center.functions (U : Set X))

theorem acyclic_of_stein [T2Space X] [SecondCountableTopology U] (h : Stein U) :
    AcyclicOne U := by
  apply acyclic_of_reduced
  intro x
  let _ := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  let _ := U.isOpen.locallyCompactSpace
  have hv := Oka.Stein.IsStein.structure_vanish h (q := 1) (by decide)
  exact @Subsingleton.elim _ hv x 0

end Panels

end
end ANNS.ChapterIV.JetTopology
