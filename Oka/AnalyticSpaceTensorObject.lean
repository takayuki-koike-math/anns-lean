module

public import Oka.AnalyticSpace
public import Oka.ModuleFlasque
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! Tensor product of arbitrary module sheaves on an analytic space via mathlib's presheaf tensor and sheafification. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}

open scoped TensorProduct

abbrev comm (X : AnalyticSpace) (U : Opens X) : CommRing (Coeff X.R U) :=
  { (inferInstance : Ring (Coeff X.R U)) with mul_comm := X.T.comm }

def rings (X : AnalyticSpace) : (Opens X)ᵒᵖ ⥤ CommRingCat.{0} where
  obj U := let _ := comm X U.unop; CommRingCat.of (Coeff X.R U.unop)
  map {U V} i :=
    let _ := comm X U.unop
    let _ := comm X V.unop
    CommRingCat.ofHom (X.R.obj.map i).hom
  map_id := by intro U; ext s; exact ConcreteCategory.congr_hom (X.R.obj.map_id U) s
  map_comp := by intro U V W i j; ext s; exact ConcreteCategory.congr_hom (X.R.obj.map_comp i j) s

abbrev underlying (M : SheafOfModules.{0} X.R) :
    PresheafOfModulesOfCommRing.{0} (rings X) := M.val

abbrev presheaf (M N : SheafOfModules.{0} X.R) : PresheafOfModules.{0} X.R.obj :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj (underlying M) (underlying N)

abbrev sheafify (X : AnalyticSpace) :=
  PresheafOfModules.sheafification (R := X.R) (𝟙 X.R.obj)

def obj (M N : SheafOfModules.{0} X.R) : SheafOfModules.{0} X.R :=
  (sheafify X).obj (presheaf M N)

abbrev adj (X : AnalyticSpace) :=
  PresheafOfModules.sheafificationAdjunction (R := X.R) (𝟙 X.R.obj)

def pair (s : Sec M U) (t : Sec N U) : Sec (obj M N) U :=
  let _ := comm X U
  ((adj X).unit.app (presheaf M N)).app (op U) (s ⊗ₜ[Coeff X.R U] t)
end Tensor
end Oka.Grauert.AnalyticSpace
