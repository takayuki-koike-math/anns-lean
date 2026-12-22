module

public import ANNSUedaBridge.FormalAdicProposition
public import ANNSUedaBridge.AdicSheafCanonical

/-! # ANNS IV.2.23. Transport of the common support and of its ringed structure -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Support

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J D : DefiningIdeal R}
    {m n : ℕ}

variable {P Q : Set R.space}

/-- The identity of the underlying subsets gives the base of the comparison. -/
def baseIso (e : P = Q) : TopCat.of P ≅ TopCat.of Q where
  hom := sameCenter (R:=R) e
  inv := sameCenter (R:=R) e.symm
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ => rfl
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun _ => rfl

def move (J : DefiningIdeal R) (e : P = Q) :
    (TopCat.Sheaf.pushforward CommRingCat (sameCenter (R:=R) e)).obj (Model.completed J P) ≅
      Model.completed J Q := by
  subst Q
  exact Iso.refl _

theorem move_analytic (J : DefiningIdeal R) (e : P = Q)
    (B : Opens R.space) (s : Sections R.space B) :
    (move J e).inv.hom.app (op (Model.onCenter Q B)) (Model.restrictAnalytic J Q B s) =
      Model.restrictAnalytic J P B s := by
  subst Q
  rfl

variable (r : IsComplexSpace R) (hj : J.IsCoherent) (hd : D.IsCoherent)
    (e : J.support = D.support)

/-- The sheaf map is the previous comparison of the two filtrations,
followed by transport back to the support of J. -/
def comparison :
    Model.completed D D.support ≅
      (TopCat.Sheaf.pushforward CommRingCat (sameCenter (R:=R) e)).obj
        (Model.completed J J.support) :=
  Model.proposition_2_23 r hd hj e.symm D.support ≪≫ (move J e).symm

theorem comparison_analytic (B : Opens R.space) (s : Sections R.space B) :
    (comparison r hj hd e).hom.hom.app (op (Model.onCenter D.support B))
      (Model.restrictAnalytic D D.support B s) = Model.restrictAnalytic J J.support B s := by
  refine (congrArg ((move J e).inv.hom.app (op (Model.onCenter D.support B)))
    (Model.proposition_2_23_over r hd hj e.symm (U:=Model.onCenter D.support B)
      (fun p => p.property) s)).trans ?_
  exact move_analytic J e B s

end FormalPrinciple.Change.FormalSpace.Support
end
end ANNS.ChapterIV.JetTopology
