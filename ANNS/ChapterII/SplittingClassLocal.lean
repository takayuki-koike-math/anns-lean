module

public import ANNS.ChapterII.SplittingClassNatural

/-! # ANNS II.3.108. Local lifts as genuine morphisms on the open subsites. -/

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

structure Lifts {M : Modules.Mod X} (C : ShortComplex (Modules.Mod X))
    (a : M ⟶ C.X₃) (U : ι → Opens X) where
  σ : ∀ i, M.over (U i) ⟶ C.X₂.over (U i)
  lifts : ∀ i, σ i ≫ C.g.over (U i) = a.over (U i)

abbrev Rep (C : ShortComplex (Modules.Mod X)) (a : M ⟶ C.X₃) (U : ι → Opens X) :=
  Representative (C.map (functor M)) (globals M C.X₃ a) U

include h hm in
theorem exists_lifts (a : M ⟶ C.X₃) :
    ∃ U : X → Opens X, iSup U = ⊤ ∧ Nonempty (Lifts C a U) := by
  obtain ⟨U,hu,⟨r⟩⟩ := exists_representative (post_exact (framed hm) h) (globals M C.X₃ a)
  refine ⟨U,hu,⟨fun i ↦ (localHom M C.X₂ (U i)).symm (along i le_rfl r.lift),?_⟩⟩
  intro i
  exact congrArg (localHom M C.X₃ (U i)).symm (r.lift_apply i le_rfl)

namespace Lifts
variable {a : M ⟶ C.X₃} (b : Lifts C a U)

def sections (i : ι) : sectionAt (homSheaf M C.X₂) (U i) :=
  localHom M C.X₂ (U i) (b.σ i)

theorem sections_lift (i : ι) :
    (post M C.g).val.app (op (U i)) (b.sections i) =
      (homSheaf M C.X₃).val.map (homOfLE (le_top : U i ≤ ⊤)).op (globals M C.X₃ a) :=
  congrArg (localHom M C.X₃ (U i)) (b.lifts i)

def rep : Rep C a U :=
  ofSections (post_exact (framed hm) h) (s := globals M C.X₃ a) b.sections b.sections_lift

end Lifts

end ANNS.ChapterII.Ringed.SplittingClass
