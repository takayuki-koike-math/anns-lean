module

public import Oka.BundleMapResidueChange
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Corank of a coherent arrow from a comparison with a linear map on the residue spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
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

theorem cokernel_balance {U V : ModuleCat.{0} ℂ} (w : U ⟶ V) [FiniteDimensional ℂ ↥V] :
    Module.finrank ℂ ↥(cokernel w) + Module.finrank ℂ (LinearMap.range w.hom) = Module.finrank ℂ ↥V := by
  rw [(ModuleCat.cokernelIsoRangeQuotient w).toLinearEquiv.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

def fibreCokernelIso (v : P ⟶ Q) (y : Y) {U V : ModuleCat.{0} ℂ} (w : U ⟶ V)
    (a : (residueFunctor y).obj P ≅ U) (b : (residueFunctor y).obj Q ≅ V)
    (e : (residueFunctor y).map v ≫ b.hom = a.hom ≫ w) :
    (residueFunctor y).obj (cokernel v) ≅ cokernel w :=
  PreservesCokernel.iso (residueFunctor y) v ≪≫ cokernel.mapIso _ _ a b e

theorem corank_balance (v : P ⟶ Q) (y : Y) {U V : ModuleCat.{0} ℂ} (w : U ⟶ V)
    [FiniteDimensional ℂ ↥V] (a : (residueFunctor y).obj P ≅ U) (b : (residueFunctor y).obj Q ≅ V)
    (e : (residueFunctor y).map v ≫ b.hom = a.hom ≫ w) :
    ResidueRank.corank v y + Module.finrank ℂ (LinearMap.range w.hom) = Module.finrank ℂ ↥V :=
  (congrArg (· + Module.finrank ℂ (LinearMap.range w.hom))
    (fibreCokernelIso v y w a b e).toLinearEquiv.finrank_eq).trans (cokernel_balance w)
end Oka.Grauert.AnalyticSpace.BundleMap
