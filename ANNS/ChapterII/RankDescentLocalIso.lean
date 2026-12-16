module

public import ANNS.ChapterII.RankDescentFrame
public import ANNS.ChapterII.RingedProduct

/-! # ANNS II.3.103. A morphism bijective on each subopen of a cover is an isomorphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

variable {ι : Type u} (u : M ⟶ N) (Q : ι → Opens X)

def pieces : LocalMap M N Q where
  map _ T _ := (u.val.app (op T)).hom
  natural _ _ _ _ k a := (PresheafOfModules.naturality_apply u.val (homOfLE k).op a).symm
  agree _ _ _ _ _ _ := rfl

theorem pieces_eq (h : iSup Q = ⊤) : (pieces u Q).hom h = u := by
  ext V a
  apply sec_ext h
  intro i
  let k : V.unop ⊓ Q i ≤ V.unop := inf_le_left
  exact ((pieces u Q).formula h a i k inf_le_right).trans
    (PresheafOfModules.naturality_apply u.val (homOfLE k).op a)

theorem isIso_of_local (h : iSup Q = ⊤)
    (e : ∀ i {T : Opens X}, T ≤ Q i → Function.Bijective (u.val.app (op T))) : IsIso u := by
  have H : (pieces u Q).Bijective := fun i _ k ↦ e i k
  rw [← pieces_eq u Q h]
  exact ((pieces u Q).iso h H).isIso_hom

end ANNS.ChapterII.Ringed.RankDescent
