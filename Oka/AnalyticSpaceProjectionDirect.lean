module

public import Oka.AnalyticSpaceTensorQuotient
public import Oka.AnalyticSpaceGrauert

/-! The canonical product of two direct images with values in the direct image of the tensor sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}

variable (L M)

def pairPush : Pairing (push f.lift.σ L) (push f.lift.σ M) (push f.lift.σ (Tensor.obj L M)) where
  app {U} s t := (upstairs f.lift.σ _ U).symm
    (pair (upstairs f.lift.σ L U s) (upstairs f.lift.σ M U t))
  add_left {U} s s' t := add_pair (upstairs f.lift.σ L U s)
    (upstairs f.lift.σ L U s') (upstairs f.lift.σ M U t)
  add_right {U} s t t' := pair_add (upstairs f.lift.σ L U s)
    (upstairs f.lift.σ M U t) (upstairs f.lift.σ M U t')
  smul_left {U} a s t := smul_pair (Transfer.pull f.lift.σ U a)
    (upstairs f.lift.σ L U s) (upstairs f.lift.σ M U t)
  smul_right {U} a s t := pair_smul (Transfer.pull f.lift.σ U a)
    (upstairs f.lift.σ L U s) (upstairs f.lift.σ M U t)
  res {U} _ i s t := pair_res (pre_le f.base i)
    (upstairs f.lift.σ L U s) (upstairs f.lift.σ M U t)

def product : Tensor.obj (push f.lift.σ L) (push f.lift.σ M) ⟶ push f.lift.σ (Tensor.obj L M) :=
  (pairPush f L M).desc

theorem product_pair (s : Sec (push f.lift.σ L) U) (t : Sec (push f.lift.σ M) U) :
    action (product f L M) U (pair s t) = (upstairs f.lift.σ _ U).symm
      (pair (upstairs f.lift.σ L U s) (upstairs f.lift.σ M U t)) :=
  (pairPush f L M).desc_pair s t

variable {L M}

@[reassoc]
theorem product_natural (l : L ⟶ L') (m : M ⟶ M') :
    Tensor.map ((direct f.lift.σ).map l) ((direct f.lift.σ).map m) ≫ product f L' M' =
      product f L M ≫ (direct f.lift.σ).map (Tensor.map l m) := by
  apply Tensor.ext
  intro U s t
  rw [← action_comp,← action_comp,map_pair,product_pair,product_pair]
  exact (map_pair l m (upstairs f.lift.σ L U s) (upstairs f.lift.σ M U t)).symm
end Projection
end Oka.Grauert.AnalyticSpace
