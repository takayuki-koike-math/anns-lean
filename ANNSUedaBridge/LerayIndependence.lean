module

public import ANNSUedaBridge.TransferClass
public import ANNSUedaBridge.CountablePresentation

/-! # ANNS IV.1.40. Independence for cofinal families with H¹-acyclic patches. -/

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

/-- Only vanishing on the patches, with no assumption about higher
intersections, is needed in degree one. -/
def LerayOne : Prop :=
  ∀ W : Opens X,C ⊆ W → ∃ i,∀ j,(P i).patch j ≤ W ∧ Panels.AcyclicOne ((P i).patch j)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

include hc in
theorem generates_of_leray (h : LerayOne P) : Generates P := by
  intro x
  obtain ⟨D,u,hu⟩ := generates_all hc x
  obtain ⟨i,hi⟩ := h (iSup D.patch) (fun p hp => Opens.mem_iSup.mpr (D.covers p hp))
  obtain ⟨v,hv⟩ := Panels.transfer (E := P i) u (fun j => (hi j).1) (fun j => (hi j).2)
  exact ⟨i,v,hv.trans hu⟩

include hr hc in
theorem natural_eq [Countable ι] (h : LerayOne P) : natural C = topology P :=
  (equal_all P hr hc (generates_of_leray P hc h)).symm

include hr hc in
theorem independent [Countable ι] (h : LerayOne P)
    {κ : Type} [Countable κ] (Q : κ → Panels C) (k : LerayOne Q) :
    topology P = topology Q :=
  (natural_eq P hr hc h).symm.trans (natural_eq Q hr hc k)

end Families

end
end ANNS.ChapterIV.JetTopology
