module

public import ANNS.ChapterII.DerivedFunctorBasics
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-! # ANNS II.3.47(iii). Cokernels of embeddings of short exact sequences -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ANNS.ChapterII

universe u v

namespace Horseshoe

variable {C : Type u} [Category.{v} C] [Abelian C]

variable {S T : ShortComplex C} (i : S ⟶ T) [Mono i]
    (hs : S.ShortExact) (ht : T.ShortExact)

def quotientSnake (hs : S.ShortExact) (ht : T.ShortExact) : SnakeInput C where
  L₀ := kernel i
  L₁ := S
  L₂ := T
  L₃ := cokernel i
  v₀₁ := kernel.ι i
  v₁₂ := i
  v₂₃ := cokernel.π i
  w₀₂ := kernel.condition i
  w₁₃ := cokernel.condition i
  h₀ := kernelIsKernel i
  h₃ := cokernelIsCokernel i
  L₁_exact := hs.exact
  epi_L₁_g := hs.epi_g
  L₂_exact := ht.exact
  mono_L₂_f := ht.mono_f

include hs ht in
theorem quotient_shortExact : (cokernel i).ShortExact := by
  let P := quotientSnake i hs ht
  have hz : IsZero P.L₀.X₃ := Functor.map_isZero π₃ (isZero_kernel_of_mono i)
  have he : Epi P.L₂.g := ht.epi_g
  exact { exact := P.L₃_exact
          mono_f := P.L₂'_exact.mono_g (hz.eq_of_src _ _)
          epi_g := inferInstanceAs (Epi P.L₃.g) }

end Horseshoe

end ANNS.ChapterII
