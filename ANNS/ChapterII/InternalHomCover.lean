module

public import ANNS.ChapterII.InternalHomCharts
public import ANNS.ChapterII.RingedFiniteFlat

/-! # ANNS II.3.103, II.3.108. An open cover by compatible coordinate modules implies flatness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

theorem cover (h : IsFramed M) :
    ∃ B : X → Opens X, iSup B = ⊤ ∧
      ∀ x : X, ∃ I : Type u, Finite I ∧ Nonempty (Chart M (B x) I) := by
  choose B hb e using h
  exact ⟨B,top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hb x⟩),e⟩

theorem flat (h : IsFramed M) : Modules.Flat M := by
  obtain ⟨B,hb,e⟩ := cover h
  apply Twist.flat_of_flat_sections M hb
  intro x V k
  obtain ⟨I,hI,⟨c⟩⟩ := e x
  let := Fintype.ofFinite I
  have : Module.Free (R X V) (sec M V) := Module.Free.of_equiv (c.coord k).symm
  infer_instance

end ANNS.ChapterII.Ringed.InternalHom
