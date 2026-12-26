module

public import ANNSUedaBridge.JetNeighborhoodCohomology

/-! # ANNS IV.2.27, IV.2.30. The quotient formula for open cohomology in every degree -/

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
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}
open ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
open Oka.Grauert Oka.Transfer
attribute [local instance] stageScalar stageTopology stageAdd
variable {h : IsComplexSpace R} {V : κ → Opens R.space}


open scoped ANNS.ChapterIII.SectionTopology
theorem quotient_classes {Y : AnalyticSpace} (E : SheafOfModules.{0} Y.R)
    [Cech.Models E] (W : ι → Opens Y) (q : ℕ) :
    Topology.IsQuotientMap (Cech.classMap E W q) :=
  (Cech.boundaries E W q).range.isQuotientMap_mkQ

variable (m : Coherent M) (q : ℕ) (P : ChartFamily h J)

/-- The quotient formula (218), with the kernel of the actual Čech
differential as domain and H^q on the open union as target. -/
theorem open_quotient :
    let _ := CoherentCech.cycleTopology h m P.sets q
    let _ := openTopology m q P
    Topology.IsQuotientMap (fun x : CoherentCech.Cycles h m P.sets q =>
      openClass m P.data q (CoherentCech.classOfCycle h m P.sets q x)) := by
  let _ := CoherentCech.models h m
  let _ := CoherentCech.cycleTopology h m P.sets q
  let _ := openTopology m q P
  let _ := openScalar m q P
  exact (classHomeo m q P).toHomeomorph.isQuotientMap.comp
    (quotient_classes (Y:=OkaSpace.analytic h) M P.sets q)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
