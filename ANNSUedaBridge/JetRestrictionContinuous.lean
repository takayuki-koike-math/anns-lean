module

public import ANNSUedaBridge.JetRestrictionFinal

/-! # ANNS IV.2.27, IV.2.30. Proposition IV.2.27 on the locally convex final topology -/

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


attribute [local instance] stageScalar stageTopology stageAdd

variable {B : Type*} {h : IsComplexSpace R} (D : B → ChartFamily h J)
    (m : Coherent M) (q : ℕ)

theorem continuous_to_finite {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [T2Space E] (f : onCenter J M q →ₗ[ℂ] E)
    (c : ∀ i, Continuous (f.comp (stageMap m q (D i)))) :
    let _ := familyTopology D m q
    Continuous f := by
  let _ := familyTopology D m q
  let e := (Module.finBasis ℂ E).equivFun
  have t : Continuous (e.toLinearMap.comp f) := (family_iff D m q _).mpr
    (fun i => e.toLinearMap.continuous_of_finiteDimensional.comp (c i))
  exact (e.symm.toLinearMap.continuous_of_finiteDimensional.comp t).congr
    (fun x => e.symm_apply_apply _)

theorem continuous_rho (hj : J.IsCoherent) (k : IsCompact J.support) (n : ℕ) :
    let _ := familyTopology D m q
    let _ := jetTopology J M q n
    Continuous (rhoLinear J M q n) := by
  let _ := jetTopology J M q n
  let _ : IsModuleTopology ℂ (onJet J M q n) := ⟨rfl⟩
  let _ := IsModuleTopology.isTopologicalAddGroup ℂ (onJet J M q n)
  let _ := jet_finite h hj m k q n
  let _ := jet_hausdorff h hj m k q n
  exact continuous_to_finite D m q (rhoLinear J M q n)
    (fun i => stage_continuous hj m k (D i).data q n)

/-- IV.2.27 in the final locally convex Čech presentation. -/
theorem proposition_2_27 (A : ANM) [CompactSpace A.center.space] {F : Sh A.X}
    (hF : Coherent F) (q n : ℕ) :
    let _ := germTopology A.complex A.I hF q
    let _ := jetTopology A.I F q n
    FiniteDimensional ℂ (onJet A.I F q n) ∧ T2Space (onJet A.I F q n) ∧
      Continuous (rhoLinear A.I F q n) :=
  ⟨(proposition_2_27_target A hF q n).1,(proposition_2_27_target A hF q n).2,
    continuous_rho (h:=A.complex) id hF q A.coherent (compact_support_of_center A) n⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit
