module

public import ANNSUedaBridge.FormalIVAnalyticRecovery
public import ANNSUedaBridge.FormalIVRelativeChange

/-! # ANNS IV.2.16. Base change over the upper finite stage -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

namespace AnalyticFamily
variable (E : AnalyticFamily R)

/-- Adjunction along the inclusion X(n) → X(m) converts the transition
into a morphism with source the extension of scalars of E(m) to X(n). -/
abbrev tensorMap (d : n ≤ m) : tensorStage d (E.obj m) ⟶ E.obj n :=
  induced d (E.down d)

theorem tensorMap_over (d : n ≤ m) :
    transitionEquiv d _ _ (E.tensorMap d) = E.down d :=
  (transitionEquiv d _ _).apply_symm_apply _

theorem tensorMap_unique (d : n ≤ m) (f : tensorStage d (E.obj m) ⟶ E.obj n)
    (p : transitionEquiv d _ _ f = E.down d) : f = E.tensorMap d :=
  (transitionEquiv d _ _).injective (p.trans (E.tensorMap_over d).symm)

theorem tensorMap_change (d : n ≤ m) :
    (relativeIso d (E.obj m)).hom ≫ E.tensorMap d = E.change d :=
  relativeIso_hom _ _

def TensorCompatible : Prop := ∀ {n m} (d : n ≤ m), IsIso (E.tensorMap d)

theorem tensor_iff : E.TensorCompatible ↔ E.Changes :=
  ⟨fun b _ _ d => (induced_iff d (E.down d)).mp (b d),
    fun b _ _ d => (induced_iff d (E.down d)).mpr (b d)⟩

theorem tensor_quotient_iff :
    E.TensorCompatible ↔ ∀ {n m} (d : n ≤ m), QuotientMap n (E.down d) :=
  E.tensor_iff.trans E.changes_iff

end AnalyticFamily

end FormalModules

end ANNS.ChapterIV.SteinLimit
