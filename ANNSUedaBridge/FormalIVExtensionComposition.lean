module

public import ANNSUedaBridge.FormalIVDirectPoint
public import ANNSUedaBridge.FiniteJetImmersion
public import ANNS.ChapterIII.PullDivisorFrame

/-! # ANNS IV.2.16. Direct image along a composite of two finite immersions -/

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

def directComp {X Y Z : RingedSpace.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Modules.direct f ⋙ Modules.direct g ≅ Modules.direct (f ≫ g) :=
  SheafOfModules.pushforwardComp (Modules.mapRing g) (Modules.mapRing f)

abbrev relative (R : LocRingSpC) (d : n ≤ m) :
    (stage R n).space.toRingedSpace ⟶ (stage R m).space.toRingedSpace :=
  Cartier.Pullback.ringed (JetStage.inclusion (ideal R) d)

theorem relative_over (R : LocRingSpC) (d : n ≤ m) :
    relative R d ≫ (thick (ideal R) m).ambient = (thick (ideal R) n).ambient :=
  congrArg (fun f : stage R n ⟶ R => Cartier.Pullback.ringed f) (JetStage.inclusion_over (ideal R) d)

def imageComp (R : LocRingSpC) (d : n ≤ m) :
    Modules.direct (relative R d) ⋙ Modules.direct (thick (ideal R) m).ambient ≅
      Modules.direct (thick (ideal R) n).ambient :=
  directComp _ _ ≪≫ eqToIso (congrArg Modules.direct (relative_over R d))

end FormalModules

end ANNS.ChapterIV.SteinLimit
