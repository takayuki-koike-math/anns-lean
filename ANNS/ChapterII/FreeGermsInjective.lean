module

public import ANNS.ChapterII.FreeGermsKernel

/-! # ANNS II.3.103, Stacks 01C6. Local injectivity on the slice site by truncation and the stalkwise coordinate test. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

variable (p : FrameGerms.Data M U I)

theorem combine_natural {W V : Over U} (k : W ⟶ V) (a : (localFree U I).val.obj (op V)) :
    combine p W ((localFree U I).val.map k.op a) = resM k.left.le (combine p V a) :=
  PresheafOfModules.naturality_apply (assemble p).val k.op a

theorem locally_injective (V : Over U) (a b : (localFree U I).val.obj (op V))
    (he : combine p V a = combine p V b) (hx : x ∈ V.left) :
    ∃ (D : Over U) (k : D ⟶ V), x ∈ D.left ∧
      (localFree U I).val.map k.op a = (localFree U I).val.map k.op b := by
  obtain ⟨D,k,hd,s,hs⟩ := support_near V x hx (a - b)
  refine ⟨D,k,hd,sub_eq_zero.mp ?_⟩
  have h := kernel p D _ s (hs s le_rfl)
  have hz : combine p D ((localFree U I).val.map k.op (a-b)) = 0 := by
    rw [combine_natural,map_sub,he,sub_self]
    exact map_zero (M.val.map (homOfLE k.left.le).op).hom
  have ht := h hz
  rw [map_sub] at ht
  exact ht

theorem injective :
    Sheaf.IsLocallyInjective ((SheafOfModules.toSheaf (ringAt X U)).map (assemble p)) := by
  constructor
  intro V a b e
  rw [GrothendieckTopology.mem_over_iff]
  intro x hx
  obtain ⟨D,k,hd,h⟩ := locally_injective p V.unop a b e hx
  exact ⟨D.left,k.left,⟨D,k,𝟙 _,h,Subsingleton.elim _ _⟩,hd⟩

end ANNS.ChapterII.Ringed.FreeGerms
