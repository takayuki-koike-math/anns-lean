module

public import ANNS.ChapterII.RingedRank

/-! # II.3.103. Trivializations on sections commute with restriction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

open SheafOfModules
namespace LocalCoordinates
variable {I : Type u} [Finite I]


abbrev copies (U : Opens X) (I : Type u) (_ : I) :=
  unit ((ring X).over U)

abbrev Trivialization (M : Modules.Mod X) (U : Opens X) (I : Type u) :=
  M.over U ≅ ∏ᶜ (copies U I)

attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

def chart (q : LocalGeneratorsData.{u} M) [q.IsLocallyFreeData] (i : q.I)
    [Finite (q.generators i).I] : Trivialization M (q.X i) (q.generators i).I :=
  let F := copies (q.X i) (q.generators i).I
  localBasis q i ≪≫ (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F

variable (e : Trivialization M U I)

def coords (h : T ≤ U) : sec M T ≃ₗ[R X T] (I → R X T) :=
  let G := SheafOfModules.evaluation.{u} ((ring X).over U) (op (Over.mk (homOfLE h)))
  let F := copies U I
  let l := G.mapIso e ≪≫ PreservesProduct.iso G F ≪≫ ModuleCat.piIsoPi (fun i ↦ G.obj (F i))
  l.toLinearEquiv

theorem coords_apply (h : T ≤ U) (a : sec M T) (j : I) :
    coords e h a j = (e.hom ≫ Pi.π (copies U I) j).val.app (op (Over.mk (homOfLE h))) a := by
  let G := SheafOfModules.evaluation.{u} ((ring X).over U) (op (Over.mk (homOfLE h)))
  let F := copies U I
  let Y := fun i ↦ G.obj (F i)
  have hh : G.map e.hom ≫ (PreservesProduct.iso G F).hom ≫ (ModuleCat.piIsoPi Y).hom ≫
      ModuleCat.ofHom (LinearMap.proj j : (∀ i : I, Y i) →ₗ[R X T] Y j) =
      G.map (e.hom ≫ Pi.π F j) := by
    erw [ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom,piComparison_comp_π,
      G.map_comp]
  exact ConcreteCategory.congr_hom hh a

theorem coords_res (h : T ≤ U) (k : D ≤ T) (a : sec M T) (j : I) :
    coords e (k.trans h) (resM k a) j = resR k (coords e h a j) := by
  rw [coords_apply,coords_apply]
  exact PresheafOfModules.naturality_apply (e.hom ≫ Pi.π (copies U I) j).val (Over.homMk
    (U := Over.mk (homOfLE (k.trans h))) (V := Over.mk (homOfLE h)) (homOfLE k)).op a

end LocalCoordinates


end Twist
end Descent
end ANNS.ChapterII.Ringed
