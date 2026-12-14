module

public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# ANNS II.3.27: equalizer with zero and coequalizer with zero in modules

The witnesses are the actual kernel submodule and quotient by the range. The
inclusion and quotient map are identified explicitly, as required by the source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v

variable {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (f : M ⟶ N)

def example_3_27_kernel : IsLimit (ModuleCat.kernelCone f) := ModuleCat.kernelIsLimit f

theorem example_3_27_kernel_inclusion :
    (ModuleCat.kernelCone f).ι = ModuleCat.ofHom f.hom.ker.subtype := rfl

def example_3_27_cokernel : IsColimit (ModuleCat.cokernelCocone f) :=
  ModuleCat.cokernelIsColimit f

theorem example_3_27_cokernel_projection :
    (ModuleCat.cokernelCocone f).π = ModuleCat.ofHom f.hom.range.mkQ := rfl

end ANNS.ChapterII
