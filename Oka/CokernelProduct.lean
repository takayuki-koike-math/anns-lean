module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The exact sequence of cokernels when the second arrow is monic. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.CokernelProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C} (i : X ⟶ Y) (m : Y ⟶ Z)
open kernelCokernelCompSequence


abbrev row : ShortComplex C := (snakeInput i m).L₃

theorem shortExact [Mono m] : (row i m).ShortExact := by
  have hi : Mono (row i m).f :=
    (snakeInput i m).L₂'_exact.mono_g
      ((isZero_kernel_of_mono m).eq_of_src (snakeInput i m).L₂'.f 0)
  have he : Epi (row i m).g := by
    have : Epi (snakeInput i m).L₂.g := inferInstanceAs (Epi (biprod.snd : Y ⊞ Z ⟶ Z))
    exact ShortComplex.SnakeInput.epi_L₃_g _
  exact ShortComplex.ShortExact.mk' (snakeInput i m).L₃_exact hi he

variable {i m}

def quotientIso {e : i ≫ m = 0} (h : (ShortComplex.mk i m e).ShortExact) :
    cokernel i ≅ Z := by
  have := h.epi_g
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel i) h.exact.gIsCokernel

end Oka.Grauert.CokernelProduct
