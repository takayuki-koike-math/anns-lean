module

public import ANNS.ChapterII.FreeGermsLifts
public import ANNS.ChapterII.FreeGermsInjective

/-! # ANNS II.3.103, Stacks 01C6. Local surjectivity on the slice site and the resulting free-module isomorphism. -/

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

theorem locally_surjective (V : Over U) (a : sec M V.left) (hx : x ∈ V.left) :
    ∃ (D : Over U) (k : D ⟶ V), x ∈ D.left ∧ ∃ b, combine p D b = resM k.left.le a := by
  obtain ⟨W,l,hw,b,hb⟩ := lift_germ p V.hom.le hx (germ M hx a)
  obtain ⟨T,ht,m,n,he⟩ := equal_after hw hx _ _ hb
  let D := Over.mk (homOfLE (n.trans V.hom.le))
  let v : D ⟶ V := Over.homMk (homOfLE n)
  let t : D ⟶ Over.mk (homOfLE (l.trans V.hom.le)) := Over.homMk (homOfLE m)
  exact ⟨D,v,ht,(localFree U I).val.map t.op b,(combine_natural p t b).trans he⟩

theorem surjective :
    Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf (ringAt X U)).map (assemble p)) := by
  constructor
  intro V a
  rw [GrothendieckTopology.mem_over_iff]
  intro x hx
  obtain ⟨D,k,hd,b,h⟩ := locally_surjective p V a hx
  exact ⟨D.left,k.left,⟨D,k,𝟙 _,⟨b,h⟩,Subsingleton.elim _ _⟩,hd⟩

theorem isIso : IsIso (assemble p) := by
  have : IsIso ((SheafOfModules.toSheaf (ringAt X U)).map (assemble p)) :=
    (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨injective p,surjective p⟩
  exact isIso_of_reflects_iso (assemble p) (SheafOfModules.toSheaf (ringAt X U))

def localBasis : M.over U ≅ localFree U I :=
  letI := isIso p
  (asIso (assemble p)).symm

end ANNS.ChapterII.Ringed.FreeGerms
