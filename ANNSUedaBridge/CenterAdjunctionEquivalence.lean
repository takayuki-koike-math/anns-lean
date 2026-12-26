module

public import ANNSUedaBridge.CenterAdjunctionFunctors

/-! # ANNS IV.1.14. The bijection on Hom sets from explicit factorization -/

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

def restrictToCenter (f : whole X ⟶ A) : X.X ⟶ A.center :=
  A.radical.lift _ (evaluate_radical f)

theorem restrictToCenter_comp (f : whole X ⟶ A) :
    restrictToCenter f ≫ A.radical.inclusionMap = evaluate f :=
  A.radical.lift_comp _ _

def fromCenter (g : X.X ⟶ A.center) : whole X ⟶ A :=
  fromWhole _ (inclusion_kills g)

theorem evaluate_fromCenter (g : X.X ⟶ A.center) :
    evaluate (fromCenter g) = g ≫ A.radical.inclusionMap := evaluate_fromWhole _ _

theorem fromCenter_restrictToCenter (f : whole X ⟶ A) :
    fromCenter (restrictToCenter f) = f :=
  evaluate_injective X A ((evaluate_fromCenter _).trans (restrictToCenter_comp f))

theorem restrictToCenter_fromCenter (g : X.X ⟶ A.center) :
    restrictToCenter (fromCenter g) = g :=
  (cancel_mono A.radical.inclusionMap).mp
    ((restrictToCenter_comp _).trans (evaluate_fromCenter g))

/-- The bijection of IV.1.14. -/
def centerEquiv (X : RedCpxSp) (A : ANM) :
    (E.obj X ⟶ A) ≃ (X ⟶ Z.obj A) where
  toFun f := ObjectProperty.homMk (ObjectProperty.homMk (restrictToCenter f))
  invFun g := fromCenter g.hom.hom
  left_inv := fromCenter_restrictToCenter
  right_inv g := RedCpxSp.forget.map_injective (restrictToCenter_fromCenter g.hom.hom)

theorem centerEquiv_apply (f : E.obj X ⟶ A) :
    (centerEquiv X A f).hom.hom = restrictToCenter f := rfl

theorem centerEquiv_symm (g : X ⟶ Z.obj A) :
    (centerEquiv X A).symm g = fromCenter g.hom.hom := rfl

end ANM
end
end ANNS.ChapterIV