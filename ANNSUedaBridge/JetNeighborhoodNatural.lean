module

public import ANNSUedaBridge.JetNeighborhoodCohomology

/-! # ANNS IV.2.27, IV.2.30. Identification of the final topology of open cohomology with the one on the center -/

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


variable {B : Type*} (D : B → ChartFamily h J) (m : Coherent M) (q : ℕ)

/-- IV.1.39's final topology from the open cohomology groups in (277).
Each is given the quotient topology (218). -/
abbrev naturalTopology : TopologicalSpace (onCenter J M q) := by
  let _ : ∀ i, Module ℂ (openH M q (D i)) := fun i => openScalar m q (D i)
  let _ : ∀ i, TopologicalSpace (openH M q (D i)) := fun i => openTopology m q (D i)
  exact JetTopology.finalTopology (G:=fun i => openH M q (D i)) (fun i => openLeg m q (D i))

theorem natural_eq_family : naturalTopology D m q = familyTopology D m q := by
  let _ : ∀ i, Module ℂ (openH M q (D i)) := fun i => openScalar m q (D i)
  let _ : ∀ i, TopologicalSpace (openH M q (D i)) := fun i => openTopology m q (D i)
  let _ : ∀ i, IsTopologicalAddGroup (openH M q (D i)) := fun i => open_group m q (D i)
  let r : ∀ i, openH M q (D i) →ₗ[ℂ] onCenter J M q := fun i => openLeg m q (D i)
  apply le_antisymm
  · let _ := familyTopology D m q
    let _ := family_poly D m q
    have a := (JetTopology.final_iff r (LinearMap.id (M:=onCenter J M q) (R:=ℂ))).mpr
      (fun i => (leg_continuous D m q i).comp (classHomeo m q (D i)).symm.continuous)
    exact continuous_id_iff_le.mp a
  · let _ := naturalTopology D m q
    let _ := JetTopology.polynormable r
    have a := (family_iff D m q (LinearMap.id (M:=onCenter J M q) (R:=ℂ))).mpr
      (fun i => ((JetTopology.continuous_leg r i).comp
        (classHomeo m q (D i)).continuous).congr (fun x =>
          congrArg (stageMap m q (D i)) ((classHomeo m q (D i)).symm_apply_apply x)))
    exact continuous_id_iff_le.mp a

theorem natural_eq_germ (k : IsCompact J.support) (d : CofinalAreas D) :
    naturalTopology D m q = germTopology h J m q :=
  (natural_eq_family D m q).trans (shrinking_topology D m q k d)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
