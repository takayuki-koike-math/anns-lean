module

public import ANNS.ChapterII.RankDescentHomRank

/-! # ANNS II.3.103. The canonical pure tensor and its functoriality on both factors. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open MonoidalCategory
open scoped TensorProduct

def toTensor (M N : Modules.Mod X) (U : Opens X) :
    sec M U ⊗[R X U] sec N U →ₗ[R X U] sec ((Modules.tensor N).obj M) U :=
  ((Twist.adj X).unit.app ((underlying X).obj M ⊗ (underlying X).obj N)).app (op U) |>.hom

def pureTensor (a : sec M U) (b : sec N U) : sec ((Modules.tensor N).obj M) U :=
  toTensor M N U (a ⊗ₜ[R X U] b)

theorem pureTensor_res (h : T ≤ U) (a : sec M U) (b : sec N U) :
    resM h (pureTensor a b) = pureTensor (resM h a) (resM h b) :=
  (PresheafOfModules.naturality_apply
    ((Twist.adj X).unit.app ((underlying X).obj M ⊗ (underlying X).obj N))
    (homOfLE h).op (a ⊗ₜ[R X U] b)).symm

def tensorSecond (M : Modules.Mod X) : Modules.Mod X ⥤ Modules.Mod X :=
  underlying X ⋙ tensorLeft ((underlying X).obj M) ⋙ sheafify X

theorem pureTensor_first (u : M ⟶ P) (a : sec M U) (b : sec N U) :
    ((Modules.tensor N).map u).val.app (op U) (pureTensor a b) =
      pureTensor (u.val.app (op U) a) b := by
  have he := (Twist.adj X).unit.naturality ((underlying X).map u ▷ (underlying X).obj N)
  exact congrArg (fun f ↦ f.app (op U) (a ⊗ₜ[R X U] b)) he.symm

theorem pureTensor_second (u : N ⟶ P) (a : sec M U) (b : sec N U) :
    ((tensorSecond M).map u).val.app (op U) (pureTensor a b) =
      pureTensor a (u.val.app (op U) b) := by
  have he := (Twist.adj X).unit.naturality ((underlying X).obj M ◁ (underlying X).map u)
  exact congrArg (fun f ↦ f.app (op U) (a ⊗ₜ[R X U] b)) he.symm

theorem pairing_unit (M N : Modules.Mod X) :
    (Twist.adj X).unit.app _ ≫ (underlying X).map ((InternalHom.pairing M).app N) =
      InternalHom.preTensor M N := by
  have he := (Twist.adj X).unit.naturality (InternalHom.preTensor M N)
  rw [Functor.comp_map,Functor.id_map] at he
  rw [InternalHom.pairing,Functor.map_comp,← Category.assoc]
  refine (congrArg (· ≫ (underlying X).map ((Twist.adj X).counit.app (InternalHom.homSheaf M N)))
    he.symm).trans ?_
  rw [Category.assoc,(Twist.adj X).right_triangle_components (InternalHom.homSheaf M N)]
  exact Category.comp_id _

theorem pairing_pure (a : sec N U) (f : sec (InternalHom.dual M) U) :
    ((InternalHom.pairing M).app N).val.app (op U) (pureTensor a f) = InternalHom.rankOne a f :=
  congrArg (fun g ↦ g.app (op U) (a ⊗ₜ[R X U] f)) (pairing_unit M N)

end ANNS.ChapterII.Ringed.RankDescent
