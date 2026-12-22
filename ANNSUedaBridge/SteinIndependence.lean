module

public import ANNSUedaBridge.LerayIndependence
public import ANNSUedaBridge.PatchStein

/-! # ANNS IV.1.40. The natural topology is independent of cofinal countable Stein covers. -/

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

open scoped Panels Functions
namespace Families
variable {ι : Type} (P : ι → Panels C)

/-- In the degree-one structure sheaf case, these are the features of
IV.1.38 needed for the topology. Repetitions or different finite cardinalities
in different stages are allowed. -/
def SteinCofinal : Prop :=
  ∀ W : Opens X,C ⊆ W → ∃ i,∀ j,(P i).patch j ≤ W ∧ Panels.Stein ((P i).patch j)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

theorem leray_of_stein (h : SteinCofinal P) : LerayOne P := by
  intro W hw
  obtain ⟨i,hi⟩ := h W hw
  exact ⟨i,fun j => ⟨(hi j).1,Panels.acyclic_of_stein (hi j).2⟩⟩

include hc in
theorem generates_of_stein (h : SteinCofinal P) : Generates P :=
  generates_of_leray P hc (leray_of_stein P h)

include hc hr

theorem topology_stein [Countable ι] (h : SteinCofinal P) : topology P = natural C :=
  equal_all P hr hc (generates_of_stein P hc h)

/-- IV.1.40, fixed model, q = 1 and F = O. -/
theorem independent_stein [Countable ι] (h : SteinCofinal P)
    {κ : Type} [Countable κ] (Q : κ → Panels C) (k : SteinCofinal Q) :
    topology P = topology Q :=
  (topology_stein P hr hc h).trans (topology_stein Q hr hc k).symm

end Families

end
end ANNS.ChapterIV.JetTopology
