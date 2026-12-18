module

public import Oka.BundleMapResidueDimension
public import Oka.BundleMapResiduePull

/-! Passing from the fibre at a point of a base to that of any pullback at a point over it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 57000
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

def specialize {R : SheafOfModules.{0} Z.R} (k : Z ⟶ Y) (e : (pull k).obj P ≅ R) (z : Z)
    {U : ModuleCat.{0} ℂ} (l : (residueFunctor (k.base z)).obj P ≅ U) :
    (residueFunctor z).obj R ≅ U :=
  (residueFunctor z).mapIso e.symm ≪≫ (residuePullIso k z).app P ≪≫ l

theorem rank_of_iso (P : SheafOfModules.{0} Y.R) (y : Y) (U : ModuleCat.{0} ℂ)
    (e : (residueFunctor y).obj P ≅ U) :
    fibreRank P y = Module.finrank ℂ ↥U :=
  e.toLinearEquiv.finrank_eq
end Oka.Grauert.AnalyticSpace.BundleMap
