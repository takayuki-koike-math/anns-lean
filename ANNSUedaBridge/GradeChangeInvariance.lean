module

public import ANNSUedaBridge.GradeChangeShrink

/-! # ANNS IV.2.5. Invariance of every graded piece including degree zero and the conormal module -/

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

/-- For an actual open restriction the comparison uses the open immersion
itself and the equality of extended ideal powers. -/
def restrictDegree (A : ANM) (U : Opens A.X.space) (c : A.support ⊆ U) (n : ℕ) :
    (baseChange (finiteIso (shrinking A U c) 0).hom.hom).obj (degree A n) ≅
      degree (onOpen A U) n :=
  let u := (finiteIso (shrinking A U c) 0).hom.hom
  (baseChange u).mapIso (degreeBase A n).symm ≪≫
    ((changeComp u (A.jetIn 0)).app (powerIdeal A.I n).asModule).symm ≪≫
    changeEq (shrinking_over A U c 0) (powerIdeal A.I n).asModule ≪≫
    via ((onOpen A U).jetIn 0) (A.X.inclusion U) A.I n ≪≫
    degreeBase (onOpen A U) n

def restrictConormal (A : ANM) (U : Opens A.X.space) (c : A.support ⊆ U) :
    (baseChange (finiteIso (shrinking A U c) 0).hom.hom).obj (normalDual A) ≅
      normalDual (onOpen A U) := restrictDegree A U c 1

theorem notation_2_5_invariance (A : ANM) :
    (∀ (U : Opens A.X.space) (c : A.support ⊆ U) (n : ℕ),
      Nonempty ((baseChange (finiteIso (shrinking A U c) 0).hom.hom).obj (degree A n) ≅
        degree (onOpen A U) n)) ∧
    (∀ (B : ANM) (e : A ≅ B) (n : ℕ),
      Nonempty ((baseChange (finiteIso e 0).hom.hom).obj (degree B n) ≅ degree A n)) :=
  ⟨fun U c n => ⟨restrictDegree A U c n⟩,fun _ e n => ⟨specified e n⟩⟩

end IdealGrade
end ANNS.ChapterIV.SteinLimit
