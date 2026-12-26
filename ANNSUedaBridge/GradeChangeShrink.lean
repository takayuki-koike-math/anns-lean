module

public import ANNSUedaBridge.GradeChangeSpecified
public import ANNS.ChapterIII.ContractionHull
public import ANNS.ChapterIII.ReducedFunctionSheaf
public import ANNS.ChapterIII.ExtendedGenerators

/-! # ANNS IV.2.5. Shrinking a model to an open containing the entire support -/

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
namespace IdealGrade

open LocRingSpC Resolution
attribute [local instance] OpenLift.incl_open
variable {R S T L : LocRingSpC} {A B : ANM}


open ANM

def onOpen (A : ANM) (U : Opens A.X.space) : ANM where
  X := A.X.restrict U
  complex := Contraction.open_complex A.complex U
  reduced := ReducedFunctions.reduced_open (A.X.inclusion U) A.reduced
  I := extendIdeal (A.X.inclusion U) A.I
  coherent := extend_coherent _ (Contraction.open_complex A.complex U) A.coherent

variable (A : ANM) (U : Opens A.X.space)

theorem open_support :
    (onOpen A U).support = (A.X.inclusion U).val.base ⁻¹' A.support :=
  extend_support _ _

theorem open_pulls : (onOpen A U).I.Pulls A.I (A.X.inclusion U) :=
  (below_pulls _ _ _).mp (Below.refl _)

abbrev outward : Rep (onOpen A U) A :=
  globalRep (A:=onOpen A U) (B:=A) (open_pulls A U)

def inward (c : A.support ⊆ U) : Rep A (onOpen A U) where
  dom := U
  covers := c
  map := 𝟙 _
  respects := by
    let K := extendIdeal (A.X.inclusion U) A.I
    change Below (extendIdeal (𝟙 (A.X.restrict U)) K) K
    rw [Resolution.extend_id]
    exact Below.refl _

theorem inward_acts (c : A.support ⊆ U) (a : T ⟶ A.X) (h : Inside a U) :
    (inward A U c).acts a h = into a h :=
  Category.comp_id _

theorem outward_acts (a : T ⟶ (onOpen A U).X) (h : Inside a (outward A U).dom) :
    (outward A U).acts a h = a ≫ A.X.inclusion U :=
  globalRep_acts _ _ _

def shrinking (c : A.support ⊆ U) : onOpen A U ≅ A where
  hom := (outward A U).arrow
  inv := (inward A U c).arrow
  hom_inv_id := by
    rw [← Rep.arrow_comp,← Rep.arrow_identity]
    apply Rep.arrow_eq.mpr
    apply Rep.Agree.of_forall
    intro T a k l
    rw [Rep.acts_comp,Rep.acts_identity,inward_acts]
    exact into_unique _ _ (outward_acts A U a _).symm
  inv_hom_id := by
    rw [← Rep.arrow_comp,← Rep.arrow_identity]
    apply Rep.arrow_eq.mpr
    apply Rep.Agree.of_forall
    intro T a k l
    rw [Rep.acts_comp,Rep.acts_identity,outward_acts,inward_acts,into_comp]

theorem shrinking_over (c : A.support ⊆ U) (m : ℕ) :
    (finiteIso (shrinking A U c) m).hom.hom ≫ A.jetIn m =
      (onOpen A U).jetIn m ≫ A.X.inclusion U := by
  rw [finiteIso_hom,finiteMap_over]
  exact outward_acts A U _ _

theorem shrinking_global (c : A.support ⊆ U) (m : ℕ) :
    (finiteIso (shrinking A U c) m).hom.hom = jetMap (open_pulls A U) m :=
  finiteMap_global (A:=onOpen A U) (B:=A) (open_pulls A U) m

end IdealGrade
end ANNS.ChapterIV.SteinLimit
