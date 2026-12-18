module

public import Oka.AnalyticSpaceProjectionDirect
public import Oka.SquareDerivedComparison

/-! The degree-zero pairing and its naturality in the coefficients and all source and target modules. -/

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
variable (u : N ⟶ push f.lift.σ L) (v : Tensor.obj L M ⟶ P)

def plain : Tensor.obj N (push f.lift.σ M) ⟶ push f.lift.σ P :=
  Tensor.map u (𝟙 _) ≫ product f L M ≫ (direct f.lift.σ).map v

theorem plain_pair (s : Sec N U) (t : Sec (push f.lift.σ M) U) :
    upstairs f.lift.σ P U (action (plain f u v) U (pair s t)) =
      action v (pre f.base U) (pair (upstairs f.lift.σ L U (action u U s))
        (upstairs f.lift.σ M U t)) := by
  unfold plain
  rw [← action_comp,← action_comp,map_pair,product_pair]
  rfl

def zero : Tensor.obj N ((image f 0).obj M) ⟶ (image f 0).obj P :=
  Tensor.map (𝟙 N) (Grauert.zeroth f.lift.σ M).hom ≫ plain f u v ≫ (Grauert.zeroth f.lift.σ P).inv

variable (a : N ⟶ N') (l : L ⟶ L') (m : M ⟶ M') (p : P ⟶ P')
variable (w : N' ⟶ push f.lift.σ L') (b : Tensor.obj L' M' ⟶ P')
variable (e : a ≫ w = u ≫ (direct f.lift.σ).map l) (d : Tensor.map l m ≫ b = v ≫ p)

include e d

@[reassoc]
theorem plain_natural :
    Tensor.map a ((direct f.lift.σ).map m) ≫ plain f w b =
      plain f u v ≫ (direct f.lift.σ).map p := by
  have h : Tensor.map a ((direct f.lift.σ).map m) ≫ Tensor.map w (𝟙 _) =
      Tensor.map u (𝟙 _) ≫ Tensor.map ((direct f.lift.σ).map l) ((direct f.lift.σ).map m) := by
    rw [map_comp,map_comp,e,Category.comp_id,Category.id_comp]
  unfold plain
  rw [← Category.assoc,h,Category.assoc,product_natural_assoc,Category.assoc,Category.assoc,
    ← Functor.map_comp,← Functor.map_comp,d]

theorem zero_natural :
    Tensor.map a ((image f 0).map m) ≫ zero f w b =
      zero f u v ≫ (image f 0).map p := by
  have h : Tensor.map a ((image f 0).map m) ≫ Tensor.map (𝟙 N') (Grauert.zeroth f.lift.σ M').hom =
      Tensor.map (𝟙 N) (Grauert.zeroth f.lift.σ M).hom ≫ Tensor.map a ((direct f.lift.σ).map m) := by
    rw [map_comp,map_comp,Category.comp_id,Category.id_comp]
    exact congrArg (Tensor.map a) (BaseSquare.zeroth_hom m)
  unfold zero
  rw [← Category.assoc,h,Category.assoc,plain_natural_assoc f u v a l m p w b e d,
    Category.assoc,Category.assoc,Canonical.zeroth_natural p f.lift.σ]
end Projection
end Oka.Grauert.AnalyticSpace
