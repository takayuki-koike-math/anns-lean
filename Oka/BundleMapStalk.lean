module

public import Oka.AnalyticSpaceBaseDetectEpi
public import Oka.AnalyticSpaceTensorNatural
public import Oka.TopDegreeTensor
public import Oka.FlatConePure

/-! Naturality of the tensor presentation of the pullback stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive

open scoped TensorProduct

def scalarExtension (k : Z ⟶ Y) (z : Z) (P : SheafOfModules.{0} Y.R) :
    let _ := (k.stalkMap z).toAlgebra
    Z.LocalRing z ⊗[Y.LocalRing (k.base z)] G Y.scalars P (k.base z) ≃ₗ[Z.LocalRing z]
      G Z.scalars ((pull k).obj P) z :=
  Ringed.stalkEquiv k.lift.σ Y.scalars Z.scalars z P Z.T Y.T

theorem scalarExtension_pure (k : Z ⟶ Y) (z : Z) (P : SheafOfModules.{0} Y.R)
    (a : Z.LocalRing z) (u : G Y.scalars P (k.base z)) :
    let _ := (k.stalkMap z).toAlgebra
    scalarExtension k z P (a ⊗ₜ[Y.LocalRing (k.base z)] u) = a • unitLinear k z P u :=
  Ringed.stalkEquiv_tmul k.lift.σ Y.scalars Z.scalars z P Z.T Y.T a u

theorem natural (k : Z ⟶ Y) (z : Z) (v : P ⟶ Q) :
    let _ := (k.stalkMap z).toAlgebra
    ∀ w, homAt ((pull k).map v) z (scalarExtension k z P w) =
      scalarExtension k z Q ((homAt v (k.base z)).lTensor (Z.LocalRing z) w) := by
  intro alg w
  induction w using TensorProduct.inductionOn with
  | add x y l r => simp only [map_add,l,r]
  | tmul a u =>
    rw [scalarExtension_pure,LinearMap.lTensor_tmul,scalarExtension_pure,map_smul]
    exact congrArg (a • ·) (unitLinear_natural v k z u).symm
end Oka.Grauert.AnalyticSpace.BundleMap
