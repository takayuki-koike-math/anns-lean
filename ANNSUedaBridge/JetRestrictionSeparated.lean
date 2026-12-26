module

public import ANNSUedaBridge.JetRestrictionClasses

/-! # ANNS IV.2.27, IV.2.30. Hausdorff quotients for every finite Stein family at the center -/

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

section General
open ANNS.ChapterIII.SectionTopology.Cech
variable {B : AnalyticSpace} (E : SheafOfModules.{0} B.R) [Models E]
    {W : ι → Opens B} [Finite ι]

theorem separated_classes (q : ℕ) [FiniteDimensional ℂ (Classes E W q)] :
    T2Space (Classes E W q) := by
  let : CompleteSpace (Cycles E W q) := (outgoing E W q).isClosed_ker.completeSpace_coe
  let : IsUniformAddGroup (Cycles E W q) :=
    (outgoing E W q).ker.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology (Cycles E W q) :=
    Topology.IsInducing.firstCountableTopology (f := (outgoing E W q).ker.subtype) .subtypeVal
  exact ANNS.FiniteCodimension.cokernel_t2_frechet (boundaries E W q)
end General

variable {h : IsComplexSpace R}

/-- The local jet cohomology carries the genuine quotient topology even
when the family covers just an open neighborhood of the support. -/
theorem separated_panels [Finite ι] (hj : J.IsCoherent) (hm : Coherent M)
    (k : IsCompact J.support) (b : Panels h J U) (q n : ℕ) :
    let _ := CoherentCech.topology h (Powers.quotient_coherent h hj hm n) U q
    T2Space (CoherentCech.Classes h (Powers.quotient_coherent h hj hm n) U q) := by
  let _ := CoherentCech.models h (Powers.quotient_coherent h hj hm n)
  let _ := CoherentCech.scalars h (Powers.quotient_coherent h hj hm n) U q
  let _ := CoherentCech.topology h (Powers.quotient_coherent h hj hm n) U q
  have := finite_panels hj hm k b q n
  exact separated_classes (B:=OkaSpace.analytic h) (W:=U) (Powers.quotient J M n) q

end JetCohomology
end ANNS.ChapterIV.SteinLimit
