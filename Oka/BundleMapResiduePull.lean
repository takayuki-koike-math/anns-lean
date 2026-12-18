module

public import Oka.BundleMapDetection
public import Oka.BundleMapChange
public import Oka.FibreCohomologyIdentity

/-! The residue functors themselves commute naturally with every pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank RegularSequence CategoryTheory.Limits Cohomology.FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}
variable {v : P ⟶ Q} {w : A ⟶ B}

def residuePullIso (k : Z ⟶ Y) (z : Z) :
    pull k ⋙ residueFunctor z ≅ residueFunctor (k.base z) :=
  Functor.isoWhiskerLeft (pull k) (residueToStalk z) ≪≫
    (Functor.associator (pull k) (pull (pointIn z)) (vectorStalk star)).symm ≪≫
    Functor.isoWhiskerRight
      (align k (pointIn z) (point_unique (pointIn z ≫ k) : pointIn z ≫ k = pointIn (X := Y) (k.base z)))
      (vectorStalk star) ≪≫
    (residueToStalk (k.base z)).symm

def Change.residueIso {R S : SheafOfModules.{0} Z.R} {w : R ⟶ S}
    (e : Change k v w) (z : Z) :
    (residueFunctor z).obj (cokernel w) ≅ (residueFunctor (k.base z)).obj (cokernel v) :=
  (residueFunctor z).mapIso e.cokernels.symm ≪≫ (residuePullIso k z).app _
end Oka.Grauert.AnalyticSpace.BundleMap

