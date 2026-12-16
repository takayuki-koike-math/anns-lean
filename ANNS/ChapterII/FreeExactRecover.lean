module

public import ANNS.ChapterII.FreeExactBasis

/-! # ANNS II.3.103, II.3.108. Recover the basis on the kernel from a compatible basis in the middle. -/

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

theorem recover_span (hf : Function.Injective f) (he : Function.Exact f g)
    (hw : LinearIndependent R (g ∘ w))
    (hs : Submodule.span R (Set.range (Sum.elim (f ∘ v) w)) = ⊤) :
    Submodule.span R (Set.range v) = ⊤ := by
  rw [Set.Sum.elim_range,Submodule.span_union,Set.range_comp,← Submodule.map_span] at hs
  apply top_unique
  intro z _
  obtain ⟨_,⟨a,ha,rfl⟩,b,hb,hz⟩ := Submodule.mem_sup.mp
    (show f z ∈ Submodule.map f (Submodule.span R (Set.range v)) ⊔
      Submodule.span R (Set.range w) from hs.symm ▸ Submodule.mem_top)
  have hg := congrArg g hz
  rw [map_add,he.apply_apply_eq_zero,he.apply_apply_eq_zero,zero_add] at hg
  have h0 := Submodule.disjoint_def.mp (Submodule.range_ker_disjoint hw) b hb hg
  rw [h0,add_zero] at hz
  exact hf hz ▸ ha

theorem recover_independent (hs : LinearIndependent R (Sum.elim (f ∘ v) w)) :
    LinearIndependent R v :=
  LinearIndependent.of_comp f (hs.comp Sum.inl Sum.inl_injective)

end Algebra

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
