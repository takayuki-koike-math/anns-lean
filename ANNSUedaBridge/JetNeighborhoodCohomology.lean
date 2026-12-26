module

public import ANNSUedaBridge.JetNeighborhoodSequence

/-! # ANNS IV.2.27, IV.2.30. Formula (218) and the actual maps from cohomology of open unions -/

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


/-- H^q(V,F) with V the actual open union of this family. -/
abbrev openH (M : Sh R) (q : ℕ) (P : ChartFamily h J) :=
  Along.ambient ((additive R).obj M) P.area q

variable (m : Coherent M) (q : ℕ) (P : ChartFamily h J)

abbrev openScalar : Module ℂ (openH M q P) :=
  (openClass m P.data q).symm.module ℂ

abbrev openTopology : TopologicalSpace (openH M q P) :=
  TopologicalSpace.induced (openClass m P.data q).symm (stageTopology m q P)

def classHomeo :
    let _ := openScalar m q P
    let _ := openTopology m q P
    stageGroup m q P ≃L[ℂ] openH M q P := by
  let _ := openScalar m q P
  let _ := openTopology m q P
  let e : stageGroup m q P ≃ₗ[ℂ] openH M q P :=
    ((openClass m P.data q).symm.linearEquiv ℂ).symm
  refine ⟨e,continuous_induced_rng.mpr ?_,continuous_induced_dom⟩
  exact continuous_id.congr fun x => ((openClass m P.data q).symm_apply_apply x).symm

theorem open_group :
    let _ := openTopology m q P
    IsTopologicalAddGroup (openH M q P) := by
  let _ := openTopology m q P
  exact isTopologicalAddGroup_induced (openClass m P.data q).symm.toAddMonoidHom



/-- The leg of the final topology, with domain the neighborhood group itself. -/
def openLeg :
    let _ := openScalar m q P
    openH M q P →ₗ[ℂ] onCenter J M q :=
  let _ := openScalar m q P
  (stageMap m q P).comp ((openClass m P.data q).symm.linearEquiv ℂ).toLinearMap

theorem openLeg_eq (x : openH M q P) :
    openLeg m q P x = Along.theta (X:=R.space.toTopCat) (Z:=J.support)
      (V:=P.area) P.data.covers ((additive R).obj M) q x := by
  have e := openClass_leg m P.data q ((openClass m P.data q).symm x)
  rw [AddEquiv.apply_symm_apply] at e
  exact e.symm

end JetCohomology
end ANNS.ChapterIV.SteinLimit
