module

public import ANNSUedaBridge.JetRestrictionQuotient

/-! # ANNS IV.2.27, IV.2.30. Proposition IV.2.30(i) and (iii) on the locally convex final topology -/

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


open scoped QuotientGroup
variable {h : IsComplexSpace R} {B : Type*} (D : B → ChartFamily h J)
    (m : Coherent M) (q : ℕ)

theorem family_smul :
    let _ := familyTopology D m q
    ContinuousSMul ℂ (onCenter J M q) := by
  let _ := familyTopology D m q
  let _ := family_poly D m q
  infer_instance

theorem jet_add (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) :
    let _ := jetTopology J M q n
    IsTopologicalAddGroup (onJet J M q n) := by
  let _ := jetTopology J M q n
  let _ : IsModuleTopology ℂ (onJet J M q n) := ⟨rfl⟩
  exact IsModuleTopology.isTopologicalAddGroup ℂ _

theorem jet_smul (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) :
    let _ := jetTopology J M q n
    ContinuousSMul ℂ (onJet J M q n) := by
  let _ := jetTopology J M q n
  let _ : IsModuleTopology ℂ (onJet J M q n) := ⟨rfl⟩
  infer_instance

variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X} (hF : Coherent F)

theorem proposition_2_30_i (q : ℕ) (hf : FiniteDimensional ℂ (onCenter A.I F q)) :
    let _ := germTopology A.complex A.I hF q
    let _ := jetTopology A.I F q
    let _ := family_add (h:=A.complex) (J:=A.I) id hF q
    let _ := family_smul (h:=A.complex) (J:=A.I) id hF q
    let _ := jet_add A.I F q
    let _ := jet_smul A.I F q
    ∃ k, ∀ n ≥ k, Kfor A.I F q = jetKernel A.I F q n ∧
      ∃ e : (onCenter A.I F q ⧸ Kfor A.I F q) ≃L[ℂ] (rhoLinear A.I F q n).range,
        ∀ x : onCenter A.I F q, (e (Submodule.Quotient.mk x)).val = rhoLinear A.I F q n x := by
  let _ := germTopology A.complex A.I hF q
  let _ := jetTopology A.I F q
  let _ := family_add (h:=A.complex) (J:=A.I) id hF q
  let _ := family_smul (h:=A.complex) (J:=A.I) id hF q
  let _ := jet_add A.I F q
  let _ := jet_smul A.I F q
  obtain ⟨k,t⟩ := stable_kernel A hF q hf
  refine ⟨k,fun n d => ⟨t n d,?_⟩⟩
  have u := proposition_2_27 A hF q n
  have := u.1
  have := u.2.1
  exact range_equiv _ _ (t n d) u.2.2

theorem proposition_2_30_iii (q : ℕ)
    (hs : ¬ @T2Space (onCenter A.I F q) (germTopology A.complex A.I hF q)) :
    Kfor A.I F q ≠ ⊥ := by
  intro e
  let _ := germTopology A.complex A.I hF q
  let _ := jetTopology A.I F q
  have : ∀ n, T2Space (onJet A.I F q n) := fun n => (proposition_2_27 A hF q n).2.1
  apply hs
  exact separates (rhoLinear A.I F q)
    (fun n => (proposition_2_27 A hF q n).2.2)
    ((equation_284 A hF q).symm.trans e)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
