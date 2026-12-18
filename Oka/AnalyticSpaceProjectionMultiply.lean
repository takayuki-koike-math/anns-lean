module

public import Oka.AnalyticSpaceProjectionFinite
public import Oka.AnalyticSpaceTensorUnit
public import Oka.AnalyticSpaceBaseStructureArrow

/-! Multiplication of local sections in the finite algebra with a morphism into a direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}

open ProperImage
variable (v : N ⟶ push f.lift.σ M)

def multiply : Tensor.obj (directStructure f) N ⟶ push f.lift.σ M :=
  Tensor.map (𝟙 _) v ≫ product f (SheafOfModules.unit X.R) M ≫
    (direct f.lift.σ).map (leftUnit M).hom

theorem multiply_pair (a : Sec (directStructure f) U) (s : Sec N U) :
    upstairs f.lift.σ M U (action (multiply f v) U (Tensor.pair a s)) =
      (ringUp f.lift.σ U a) • upstairs f.lift.σ M U (action v U s) := by
  unfold multiply
  rw [← action_comp,← action_comp,map_pair,product_pair]
  exact mul_pair M (ringUp f.lift.σ U a) _

@[reassoc]
theorem multiply_natural (a : N ⟶ N') (b : M ⟶ M') (w : N' ⟶ push f.lift.σ M')
    (e : a ≫ w = v ≫ (direct f.lift.σ).map b) :
    Tensor.map (𝟙 (directStructure f)) a ≫ multiply f w =
      multiply f v ≫ (direct f.lift.σ).map b := by
  apply Tensor.ext
  intro U r s
  apply (upstairs f.lift.σ _ U).injective
  rw [← action_comp,← action_comp,map_pair,multiply_pair,action_comp,e,← action_comp]
  change ringUp f.lift.σ U r • action b (pre f.base U) (upstairs f.lift.σ M U (action v U s)) =
    action b (pre f.base U) (upstairs f.lift.σ M U (action (multiply f v) U (Tensor.pair r s)))
  rw [multiply_pair,map_smul]

theorem multiply_unit (N : SheafOfModules.{0} Y.R) :
    multiply f (Ringed.unit f.lift.σ N) =
      (swap (directStructure f) N).hom ≫ ordinary f N (SheafOfModules.unit X.R) ≫
        (direct f.lift.σ).map (rightUnit ((pull f).obj N)).hom := by
  apply Tensor.ext
  intro U r s
  apply (upstairs f.lift.σ _ U).injective
  rw [← action_comp,← action_comp,swap_pair,multiply_pair]
  change _ = action (rightUnit ((pull f).obj N)).hom (pre f.base U)
    (upstairs f.lift.σ _ U (action (ordinary f N _) U (Tensor.pair s r)))
  rw [ordinary_pair]
  change _ = action (leftUnit ((pull f).obj N)).hom (pre f.base U)
    (action (swap _ _).hom (pre f.base U) (Tensor.pair _ _))
  rw [swap_pair]
  exact (mul_pair _ _ _).symm

theorem multiply_iso (N : SheafOfModules.{0} Y.R) (e : FiniteOver f.base) :
    IsIso (multiply f (Ringed.unit f.lift.σ N)) := by
  rw [multiply_unit]
  let _ := finite_ordinary f N (SheafOfModules.unit X.R) e
  infer_instance
end Projection
end Oka.Grauert.AnalyticSpace
