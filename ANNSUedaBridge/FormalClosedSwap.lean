module

public import ANNS.ChapterIII.StrictFiberVanish
public import ANNS.ChapterIII.TwoQuotients
public import ANNSUedaBridge.FormalSpaceDefinition

/-! # ANNS IV.2.17. Commuting two closed quotients over the same ambient space -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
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

open Cartier.Pullback Resolution.StrictBlowup.Product

/-- The image of D on the closed subspace cut out by J. -/
abbrev imageIdeal (J D : DefiningIdeal R) := extendIdeal J.inclusionMap D

abbrev ambientMap (J D : DefiningIdeal R) :=
  (imageIdeal J D).inclusionMap ≫ J.inclusionMap

theorem vanish_right (J D : DefiningIdeal R) : D.Vanishes (ambientMap J D) :=
  (pull_vanishes _ J.inclusionMap D).mp (IteratedQuotient.vanishes_self (imageIdeal J D))

theorem vanish_left (J D : DefiningIdeal R) : J.Vanishes (ambientMap J D) :=
  (J.kills_iff _).mp (ClosedEmbedding.kills_comp (imageIdeal J D).inclusionMap)

/-- The change in the order of the equations is canonical over the ambient space. -/
def swapMap (J D : DefiningIdeal R) :
    (imageIdeal J D).object ⟶ (imageIdeal D J).object :=
  (imageIdeal D J).lift (D.lift _ (vanish_right J D)) <| by
    apply (pull_vanishes _ D.inclusionMap J).mpr
    rw [D.lift_comp]
    exact vanish_left J D

theorem swapMap_comp (J D : DefiningIdeal R) :
    swapMap J D ≫ ambientMap D J = ambientMap J D := by
  unfold swapMap ambientMap
  rw [← Category.assoc,DefiningIdeal.lift_comp,DefiningIdeal.lift_comp]

theorem swap_twice (J D : DefiningIdeal R) :
    swapMap J D ≫ swapMap D J = 𝟙 _ := by
  rw [← cancel_mono (ambientMap J D),Category.assoc,swapMap_comp,swapMap_comp,
    Category.id_comp]

def swap (J D : DefiningIdeal R) :
    (imageIdeal J D).object ≅ (imageIdeal D J).object :=
  ⟨swapMap J D,swapMap D J,swap_twice J D,swap_twice D J⟩

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
