module

public import ANNS.ChapterII.FreeFamilyTensors

/-! # ANNS II.3.103, II.3.108. Combine generators and bases in short exact sequences of modules. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Sequence

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

namespace Algebra
variable {R A B C K : Type u} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (v : I → A) (w : K → B)

theorem span_left (he : Function.Exact f g) (hv : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span R (Set.range (f ∘ v)) = LinearMap.ker g := by
  rw [Set.range_comp,← Submodule.map_span,hv,Submodule.map_top,he.linearMap_ker_eq]

theorem span (he : Function.Exact f g) (hv : Submodule.span R (Set.range v) = ⊤)
    (hw : Submodule.span R (Set.range (g ∘ w)) = ⊤) :
    Submodule.span R (Set.range (Sum.elim (f ∘ v) w)) = ⊤ := by
  rw [Set.Sum.elim_range,Submodule.span_union,span_left f g v he hv,sup_comm,
    ← Submodule.comap_map_eq,Submodule.map_span,← Set.range_comp,hw,Submodule.comap_top]

theorem independent (hf : Function.Injective f) (he : Function.Exact f g)
    (hv : LinearIndependent R v) (hs : Submodule.span R (Set.range v) = ⊤)
    (hw : LinearIndependent R (g ∘ w)) :
    LinearIndependent R (Sum.elim (f ∘ v) w) := by
  apply (hv.map' f (LinearMap.ker_eq_bot.mpr hf)).sum_type (LinearIndependent.of_comp g hw)
  rw [span_left f g v he hs]
  exact (Submodule.range_ker_disjoint hw).symm

end Algebra

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
