module

public import ANNSUedaBridge.CenterAdjunctionEquivalence

/-! # ANNS IV.1.14. Naturality in both variables and the adjunction -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

open RedCpxSp
variable {X Y : RedCpxSp} {A B C : ANM} {R S T : LocRingSpC}

theorem left_natural (u : Y ⟶ X) (g : X ⟶ Z.obj A) :
    (centerEquiv Y A).symm (u ≫ g) = E.map u ≫ (centerEquiv X A).symm g := by
  apply evaluate_injective Y A
  rw [centerEquiv_symm,centerEquiv_symm,E_map,evaluate_fromCenter,evaluate_comp,
    evaluate_fromCenter,evaluate_wholeMap]
  exact Category.assoc _ _ _

theorem evaluate_post (f : whole X ⟶ A) (v : A ⟶ B) :
    evaluate (f ≫ v) =
      act v (evaluate f) (act_center f (whole_id_centered X)) :=
  act_comp f v (whole_id_centered X)

theorem restrict_comp (f : whole X ⟶ A) (v : A ⟶ B) :
    restrictToCenter (f ≫ v) = restrictToCenter f ≫ centerMap v := by
  apply (cancel_mono B.radical.inclusionMap).mp
  rw [restrictToCenter_comp,Category.assoc,centerMap_comp,← act_pre,evaluate_post]
  exact act_congr _ _ _ (restrictToCenter_comp f).symm

theorem right_natural (f : E.obj X ⟶ A) (v : A ⟶ B) :
    centerEquiv X B (f ≫ v) = centerEquiv X A f ≫ Z.map v :=
  RedCpxSp.forget.map_injective (restrict_comp f v)

/-- Proposition IV.1.14, with naturality of the rightward bijection on
one side and naturality of its inverse on the other. -/
def centerAdjunction : E ⊣ Z :=
  Adjunction.mkOfHomEquiv
    { homEquiv := centerEquiv
      homEquiv_naturality_left_symm := left_natural
      homEquiv_naturality_right := right_natural }

theorem adjunction_equiv (X : RedCpxSp) (A : ANM) :
    centerAdjunction.homEquiv X A = centerEquiv X A := by
  simp only [centerAdjunction,Adjunction.mkOfHomEquiv_homEquiv]

end ANM
end
end ANNS.ChapterIV