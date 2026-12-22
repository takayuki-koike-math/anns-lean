module

public import ANNSUedaBridge.FormalModuleSheaf
public import ANNSUedaBridge.FormalModuleAction

/-! # ANNS IV.2.19. Functoriality of completion, including its value on the zero morphism -/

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

variable {M N P : Sh R} {L : Type}

def morphism (J : DefiningIdeal R) (f : M ⟶ N) : sheaf J M ⟶ sheaf J N where
  val := {
    app U := ModuleCat.ofHom (X := (sheaf J M).val.obj U) (Y := (sheaf J N).val.obj U)
      { toFun := onVectors J f U.unop
        map_add' := map_add (onVectors J f U.unop)
        map_smul' := map_smul (onVectors J f U.unop) }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      rfl }


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
