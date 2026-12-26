module

public import ANNSUedaBridge.JetNeighborhoodRefine

/-! # ANNS IV.2.27, IV.2.30. The quotient is independent of the covering of a fixed open union -/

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
open ANNS.CompactCohomology ANNS.TopologicalCohomology

section General
open ANNS.ChapterIII.SectionTopology.Cech
variable {B : AnalyticSpace} {E : SheafOfModules.{0} B.R} [Models E]
    {P : ι → Opens B} {Q : κ → Opens B} [Finite ι] [Finite κ]

/-- III.2.161's quotient inverse argument only requires a bijection
on classes. It applies also to a cover of a proper open set. -/
theorem inverse_continuous (r : Refines P Q) (q : ℕ)
    (a : Function.Bijective (onClasses E r q)) :
    Continuous (LinearEquiv.ofBijective (onClasses E r q).toLinearMap a).symm := by
  let _ : CompleteSpace (Cycles E P q) := (outgoing E P q).isClosed_ker.completeSpace_coe
  let _ : CompleteSpace (Cycles E Q q) := (outgoing E Q q).isClosed_ker.completeSpace_coe
  let _ : IsUniformAddGroup (Cycles E P q) :=
    (outgoing E P q).ker.toAddSubgroup.isUniformAddGroup
  let _ : IsUniformAddGroup (Cycles E Q q) :=
    (outgoing E Q q).ker.toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology (Cycles E P q) :=
    Topology.IsInducing.firstCountableTopology (f := (outgoing E P q).ker.subtype) .subtypeVal
  let _ : FirstCountableTopology (Cycles E Q q) :=
    Topology.IsInducing.firstCountableTopology (f := (outgoing E Q q).ker.subtype) .subtypeVal
  let _ : ContinuousSMul ℝ (Cycles E P q) := IsScalarTower.continuousSMul ℂ
  exact quotient_inverse (cycleMap _ _ _ _ (square E r q)) (boundaries E P q).range
    (boundaries E Q q) (boundaries_map _ _ (zero_composite E P q) _ _
      (zero_composite E Q q) _ _ _ (lower_square E r q) (square E r q))
    (LinearEquiv.ofBijective (onClasses E r q).toLinearMap a) (fun _ => rfl)
end General

variable (m : Coherent M) {P Q : ChartFamily h J}

def changeChart (q : ℕ) (r : Refinement (X:=R.space.toTopCat) P.sets Q.sets) :
    stageGroup m q P →L[ℂ] stageGroup m q Q :=
  CoherentCech.restriction h m r q

def sameUnion (q : ℕ) (r : Refinement (X:=R.space.toTopCat) P.sets Q.sets)
    (e : iSup Q.sets = iSup P.sets) :
    stageGroup m q P ≃L[ℂ] stageGroup m q Q := by
  let _ := CoherentCech.models h m
  have a := class_bijective m P.data Q.data q r e
  exact ⟨LinearEquiv.ofBijective (changeChart m q r).toLinearMap a,
    (changeChart m q r).continuous,
    inverse_continuous (B:=OkaSpace.analytic h) (E:=M) r q a⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit
