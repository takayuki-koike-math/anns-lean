module

public import ANNSUedaBridge.IdealGradeExact

/-! # ANNS IV.2.5. Comparison -/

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

variable {R : LocRingSpC}

abbrev quotient (J : DefiningIdeal R) (n : ℕ) := cokernel (step J n)

def pushIso (J : DefiningIdeal R) (n : ℕ) :
    quotient J n ≅ push (thick J 0) (piece J n) := by
  let a := (short J n).exact
  let q := cokernel.π (step J n)
  have l : (sequence J n).f ≫ q = 0 := cokernel.condition _
  let u := cokernel.desc (step J n) (projection J n) (step_projection J n)
  have i : q ≫ u = projection J n := cokernel.π_desc _ _ _
  have j : projection J n ≫ a.desc q l = q := a.g_desc q l
  refine ⟨u,a.desc q l,?_,?_⟩
  · apply (cancel_epi q).mp
    rw [← Category.assoc,i,j,Category.comp_id]
  · apply (cancel_epi (projection J n)).mp
    rw [← Category.assoc,j,i,Category.comp_id]

theorem pushIso_hom (J : DefiningIdeal R) (n : ℕ) :
    cokernel.π (step J n) ≫ (pushIso J n).hom = projection J n :=
  cokernel.π_desc _ _ _

def inverseIso (J : DefiningIdeal R) (n : ℕ) :
    (invImage (thick J 0)).obj ((additive R).obj (quotient J n)) ≅
      (additive (thick J 0).object).obj (piece J n) :=
  (invImage (thick J 0)).mapIso ((additive R).mapIso (pushIso J n)) ≪≫
    OnSupport.returnIso (j:=(thick J 0).j) Topology.IsInducing.subtypeVal
      ((additive (thick J 0).object).obj (piece J n))

end IdealGrade
end ANNS.ChapterIV.SteinLimit
