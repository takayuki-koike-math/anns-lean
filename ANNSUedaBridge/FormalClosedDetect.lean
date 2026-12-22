module

public import ANNSUedaBridge.FormalClosedExpand

/-! # ANNS IV.2.17. Detection and compatibility of the reductions on sections -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

theorem component_eq (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space)
    (s t : Full J B) :
    component J n B s = component J n B t ↔
      jet (inherited J) n (J.pre B) s = jet (inherited J) n (J.pre B) t := by
  unfold component
  rw [(apply_injective (levelIso J n) B).eq_iff]
  rfl

theorem component_ext (J : DefiningIdeal R) {s t : Full J B}
    (e : ∀ n, component J n B s = component J n B t) : s = t :=
  jet_ext (inherited J) (B:=J.pre B) (fun n => (component_eq J n B s t).mp (e n))

theorem component_lower (J : DefiningIdeal R) (d : m ≤ n) {s t : Full J B}
    (e : component J n B s = component J n B t) :
    component J m B s = component J m B t :=
  (component_eq J m B s t).mpr (jet_lower (inherited J) (B:=J.pre B) d
    ((component_eq J n B s t).mp e))

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
