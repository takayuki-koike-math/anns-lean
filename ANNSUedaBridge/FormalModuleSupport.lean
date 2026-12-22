module

public import ANNSUedaBridge.FormalModuleStalk
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.Topology.Sheaves.Functors

/-! # ANNS IV.2.19. Inverse image of the direct image along the inclusion of the support -/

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

open ModuleTower
namespace FormalSpace.Completed
open JetStage

namespace OnSupport
variable {X Y : TopCat.{0}} {j : X ⟶ Y} 

def preFully (h : Topology.IsInducing j) : (TopCat.Presheaf.pushforward AddCommGrpCat.{0} j).FullyFaithful := by
  let e := h.adjunction.op
  have a (U) : IsIso (e.unit.app U) := by
    have r : U = ((h.functor.op ⋙ (Opens.map j).op).obj U) :=
      congrArg op (h.map_functorObj U.unop).symm
    have w : e.unit.app U = eqToHom r := Subsingleton.elim _ _
    rw [w]
    infer_instance
  let b := e.whiskerLeft AddCommGrpCat.{0}
  have c (F) (U) : IsIso ((b.unit.app F).app U) := by
    change IsIso ((e.whiskerLeft AddCommGrpCat.{0}).unit.app F |>.app U)
    rw [Adjunction.whiskerLeft_unit_app_app]
    infer_instance
  have d (F) : IsIso (b.unit.app F) := NatIso.isIso_of_isIso_app _
  have : IsIso b.unit := NatIso.isIso_of_isIso_app _
  exact b.fullyFaithfulLOfIsIsoUnit

def fully (h : Topology.IsInducing j) : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} j).FullyFaithful where
  preimage g := ObjectProperty.homMk ((preFully h).preimage g.hom)
  map_preimage g := by
    apply Sheaf.hom_ext
    exact (preFully h).map_preimage g.hom
  preimage_map g := by
    apply Sheaf.hom_ext
    exact (preFully h).preimage_map g.hom

def returnIso (h : Topology.IsInducing j) (F : X.Sheaf AddCommGrpCat.{0}) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{0} j).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} j).obj F) ≅ F := by
  letI := (fully h).full
  letI := (fully h).faithful
  exact asIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} j).counit.app F)

end OnSupport

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
