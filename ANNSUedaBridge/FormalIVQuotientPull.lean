module

public import ANNSUedaBridge.FormalModuleStalk
public import ANNS.ChapterII.PullbackStalkGerm
public import ANNS.ChapterIII.ClosedObject
public import ANNSUedaBridge.FormalIVPullbackUnit

/-! # ANNS IV.2.16. Pullback and the comparison map at a point of a closed subspace -/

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

open PullbackStalk
open scoped TensorProduct

abbrev restrictModule (D : DefiningIdeal R) (M : Sh R) : Sh D.object :=
  (Modules.inverse D.ambient).obj M

abbrev pulled (D : DefiningIdeal R) (s : Coherence.Sec M U) :
    Coherence.Sec (restrictModule D M) (D.pre U) :=
  pullSection D.ambient M U s

variable (D : DefiningIdeal R) (M : Sh R) (p : D.base)

abbrev scalarAt (D : DefiningIdeal R) (p : D.base) :
    LocalRing R p.val →+* LocalRing D.object p := D.germRestrict p

abbrev pointUnit : At M p.val →+ At (R := D.object) (restrictModule D M) p :=
  PullUnit.unit D.ambient p M

theorem pointUnit_germ (u : p.val ∈ U) (s : Coherence.Sec M U) :
    pointUnit D M p (atGerm M u s) =
      atGerm (R := D.object) (restrictModule D M) (x := p) (B := D.pre U) u (pulled D s) :=
  PullbackStalk.one_germ D.ambient p (U := U) M u s

theorem pointUnit_onto : Surjective (pointUnit D M p) :=
  PullUnit.unit_onto D.ambient p M (D.germRestrict_surjective p)

theorem pointUnit_zero (z : At M p.val) :
    pointUnit D M p z = 0 ↔
      z ∈ D.atPoint p.val • (⊤ : Submodule (LocalRing R p.val) (At M p.val)) := by
  rw [← D.germRestrict_ker p]
  exact PullUnit.unit_zero D.ambient p M (D.germRestrict_surjective p) z

abbrev scale (S : LocRingSpC) (E : Sh S) (x : S.space)
    (a : LocalRing S x) (z : At E x) : At E x := a • z

abbrev pointModule (S : LocRingSpC) (E : Sh S) (x : S.space) :
    Module (LocalRing S x) (At E x) := inferInstance

theorem pointUnit_smul (a : LocalRing R p.val) (z : At M p.val) :
    pointUnit D M p (a • z) =
      scale D.object (restrictModule D M) p (scalarAt D p a) (pointUnit D M p z) :=
  PullUnit.unit_smul D.ambient p M a z

end FormalModules

end ANNS.ChapterIV.SteinLimit
