module

public import ANNS.ChapterII.SplittingClassLift

/-! # ANNS II.3.108. Fixing one lift identifies all lifts with morphisms into the kernel. -/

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

variable {a : M ⟶ C.X₃}

def solutions (b : M ⟶ C.X₂) (hb : b ≫ C.g = a) :
    (M ⟶ C.X₁) ≃ {s : M ⟶ C.X₂ // s ≫ C.g = a} := by
  have := h.mono_f
  refine Equiv.ofBijective (fun q ↦ ⟨b + q ≫ C.f,?_⟩) ⟨?_,?_⟩
  · simp [Preadditive.add_comp,Category.assoc,hb,C.zero]
  · intro q r e
    exact (cancel_mono C.f).mp (add_left_cancel (congrArg Subtype.val e))
  · rintro ⟨s,hs⟩
    have he : (s - b) ≫ C.g = 0 := by rw [Preadditive.sub_comp,hb,hs,sub_self]
    refine ⟨h.exact.lift _ he,Subtype.ext ?_⟩
    change b + h.exact.lift _ he ≫ C.f = s
    rw [h.exact.lift_f,add_comm,sub_add_cancel]

theorem solutions_apply (b : M ⟶ C.X₂) (hb : b ≫ C.g = a) (q : M ⟶ C.X₁) :
    (solutions h b hb q).val = b + q ≫ C.f := rfl

theorem has_solutions :
    connecting h hm a = 0 ↔ Nonempty ((M ⟶ C.X₁) ≃ {s : M ⟶ C.X₂ // s ≫ C.g = a}) := by
  rw [lift_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨solutions h b hb⟩
  · rintro ⟨e⟩
    exact ⟨(e 0).val,(e 0).property⟩

end ANNS.ChapterII.Ringed.SplittingClass
