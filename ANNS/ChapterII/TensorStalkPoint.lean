module

public import ANNS.ChapterII.TensorStalkComparison
public import ANNS.ChapterII.SheafModuleStalkExactness

/-! # ANNS after II.3.104, Stacks 01CB. The commutative-stalk module functor and its agreement with the existing stalk maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

def pointMap (x : X) (f : M ⟶ N) : stalk M x →ₗ[X.presheaf.stalk x] stalk N x where
  toFun := (SheafModules.stalkMap (ring X) x f).hom
  map_add' := map_add _
  map_smul' r z := by
    obtain ⟨U,hu,l,s,_,rfl,rfl,_⟩ := scalar r z z
    change (SheafModules.stalkMap (ring X) x f).hom (germR hu l • germ M hu s) =
      germR hu l • (show stalk N x from (SheafModules.stalkMap (ring X) x f).hom (germ M hu s))
    rw [← germ_smul]
    refine (SheafModules.stalkMap_germ (ring X) x f U hu (l • s)).trans ?_
    change germ N hu (f.val.app (op U) (l • s)) = _
    rw [map_smul,germ_smul]
    exact congrArg (fun w : stalk N x ↦ germR hu l • w) (SheafModules.stalkMap_germ (ring X) x f U hu s).symm

theorem pointMap_germ (f : M ⟶ N) (hu : x ∈ U) (s : sec M U) :
    pointMap x f (germ M hu s) = germ N hu (f.val.app (op U) s) :=
  SheafModules.stalkMap_germ (ring X) x f U hu s

def point (x : X) : Modules.Mod X ⥤ ModuleCat.{u} (X.presheaf.stalk x) where
  obj M := ModuleCat.of _ (stalk M x)
  map f := ModuleCat.ofHom (pointMap x f)
  map_id M := by
    apply ConcreteCategory.hom_ext
    intro s
    exact ConcreteCategory.congr_hom ((SheafModules.stalkFunctor (ring X) x).map_id M) s
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact ConcreteCategory.congr_hom ((SheafModules.stalkFunctor (ring X) x).map_comp f g) s

theorem pointMap_id (a : stalk M x) : pointMap x (𝟙 M) a = a :=
  ConcreteCategory.congr_hom ((point x).map_id M) a

theorem pointMap_comp (f : M ⟶ N) (g : N ⟶ P) (a : stalk M x) :
    pointMap x (f ≫ g) a = pointMap x g (pointMap x f a) :=
  ConcreteCategory.congr_hom ((point x).map_comp f g) a

theorem mono_iff (f : M ⟶ N) :
    Mono f ↔ ∀ x : X, Function.Injective (pointMap x f) :=
  SheafModules.mono_iff_injective_stalkMap (O := ring X) f

theorem epi_iff (f : M ⟶ N) :
    Epi f ↔ ∀ x : X, Function.Surjective (pointMap x f) :=
  SheafModules.epi_iff_surjective_stalkMap (O := ring X) f

end ANNS.ChapterII.Ringed.TensorStalk
