module

public import ANNSUedaBridge.CenterAdjunctionNatural

/-! # ANNS IV.1.14. The fully faithful left adjoint of the center functor -/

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


theorem proposition_1_14 : Nonempty (E ⊣ Z) ∧ E.Full ∧ E.Faithful :=
  ⟨⟨centerAdjunction⟩,full_E,faithful_E⟩

def unitIso : 𝟭 RedCpxSp ≅ E ⋙ Z := asIso centerAdjunction.unit

theorem unit_over (X : RedCpxSp) :
    (unitIso.hom.app X).hom.hom ≫ (whole X).radical.inclusionMap = 𝟙 X.X :=
  (restrictToCenter_comp (𝟙 (whole X))).trans (evaluate_id X)

theorem counit_over (A : ANM) :
    evaluate (centerAdjunction.counit.app A) = A.radical.inclusionMap :=
  (evaluate_fromCenter (X:=Z.obj A) (A:=A) (𝟙 A.center)).trans (Category.id_comp _)

end ANM
end
end ANNS.ChapterIV
