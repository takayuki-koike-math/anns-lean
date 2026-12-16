module

public import ANNS.ChapterII.InternalHomLongExact
public import ANNS.ChapterII.InternalHomRestricted
public import ANNS.ChapterII.InternalHomDualMap
public import ANNS.ChapterII.SectionObstructionSections

/-! # ANNS II.3.108. The connecting class of a morphism. Vanishing means it lifts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.SplittingClass

open Modules Descent Descent.Frame InternalHom
open SheafModules.Obstruction
attribute [local instance] ANNS.ChapterII.sections_additive
universe u
variable {X : RingedSpace.{u}} {M N : Modules.Mod X}
    {C T : ShortComplex (Modules.Mod X)}
    (h : C.ShortExact) (hm : FiniteLocallyFree M) {ι : Type u} {U : ι → Opens X}

abbrev H (M N : Modules.Mod X) := (Underlying.D (ring X) 1).obj (homSheaf M N)

def connecting : (M ⟶ C.X₃) →+ H M C.X₁ where
  toFun a := obstruction (post_exact (framed hm) h) (globals M C.X₃ a)
  map_zero' := map_zero (obstruction (post_exact (framed hm) h)).hom
  map_add' a b := map_add (obstruction (post_exact (framed hm) h)).hom
    (globals M C.X₃ a) (globals M C.X₃ b)

theorem lift_iff (a : M ⟶ C.X₃) :
    connecting h hm a = 0 ↔ ∃ b : M ⟶ C.X₂, b ≫ C.g = a := by
  refine (zero_iff (post_exact (framed hm) h) (globals M C.X₃ a)).trans ⟨?_,?_⟩
  · rintro ⟨s,hs⟩
    refine ⟨(globals M C.X₂).symm s,(globals M C.X₃).injective ?_⟩
    rw [globals_post,Equiv.apply_symm_apply]
    exact hs
  · rintro ⟨b,rfl⟩
    exact ⟨globals M C.X₂ b,rfl⟩

variable (hq : FiniteLocallyFree C.X₃)

def classOf : H C.X₃ C.X₁ := connecting h hq (𝟙 C.X₃)

theorem split_iff : classOf h hq = 0 ↔ Nonempty C.Splitting := by
  refine (lift_iff h hq (𝟙 C.X₃)).trans ⟨?_,?_⟩
  · rintro ⟨s,hs⟩
    exact ⟨ShortComplex.Splitting.ofExactOfSection C h.exact s hs h.mono_f⟩
  · rintro ⟨e⟩
    exact ⟨e.s,e.s_g⟩

end ANNS.ChapterII.Ringed.SplittingClass
