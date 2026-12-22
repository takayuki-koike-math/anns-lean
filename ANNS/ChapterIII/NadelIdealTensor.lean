module

public import ANNS.ChapterIII.TensorSheafSwap
public import ANNS.ChapterIII.DefiningIdeal
public import ANNS.ChapterII.SheafModuleCriteria

/-! # ANNS III.2.135. Tensoring a flat sheaf with a sheaf of ideals -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace DefiningIdeal

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true

variable {S : RingedSpace.{0}} {M N : Modules.Mod S} {U T : Opens S}


theorem unit_natural (M : Modules.Mod S) :
    (Twist.adj S).unit.app _ ≫ (underlying S).map (((Modules.tensorUnit S).app M).hom) =
      (ρ_ ((underlying S).obj M)).hom := by
  have he := (Twist.adj S).unit.naturality (ρ_ ((underlying S).obj M)).hom
  rw [Functor.comp_map,Functor.id_map] at he
  let t := (Twist.adj S).counit.app M
  let r := (ρ_ ((underlying S).obj M)).hom
  change _ ≫ (underlying S).map ((sheafify S).map r ≫ t) = _
  rw [Functor.map_comp,← Category.assoc]
  refine (congrArg (· ≫ (underlying S).map t) he.symm).trans ?_
  rw [Category.assoc,show (Twist.adj S).unit.app ((underlying S).obj M) ≫
    (underlying S).map t = 𝟙 _ from (Twist.adj S).right_triangle_components M]
  exact Category.comp_id _

theorem right_unit (v : sec M U) (f : R S U) :
    ((Modules.tensorUnit S).app M).hom.val.app (op U)
      (pureTensor (N := SheafOfModules.unit (ring S)) v f) = f • v :=
  congrArg (fun g => g.app (op U) (TensorProduct.tmul (R S U) v f)) (unit_natural M)

variable {B : LocRingSpC} (J : DefiningIdeal B) (L : Modules.Mod B.space.toRingedSpace)

abbrev tensorWith := (Modules.tensor L).obj J.asModule

def multiply : J.tensorWith L ⟶ L :=
  (Modules.tensor L).map J.sub.ι ≫ (swap _ L).hom ≫ ((Modules.tensorUnit _).app L).hom

theorem multiply_mono (hL : Modules.Flat L) : Mono (J.multiply L) := by
  have : PreservesFiniteLimits (Modules.tensor L) := hL.1
  unfold multiply
  infer_instance

theorem multiply_injective (hL : Modules.Flat L) (U : Opens B.space) :
    Function.Injective ((J.multiply L).val.app (op U)) :=
  (SheafModules.mono_iff_sections_injective _ _).mp (J.multiply_mono L hL) U

abbrev sectionScalar {U : Opens B.space} (f : sec J.asModule U) : R B.space.toRingedSpace U := f.val

theorem multiply_pure {U : Opens B.space} (f : sec J.asModule U) (v : sec L U) :
    (J.multiply L).val.app (op U) (pureTensor f v) = J.sectionScalar f • v := by
  change ((Modules.tensorUnit _).app L).hom.val.app (op U) ((swap _ L).hom.val.app (op U)
    (((Modules.tensor L).map J.sub.ι).val.app (op U) (pureTensor f v))) = _
  rw [pureTensor_first,swap_pure]
  exact right_unit v (J.sectionScalar f)

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
