module

public import ANNS.ChapterII.GeometricPicComparison
public import ANNS.ChapterII.GeometricPicRegularity

/-! # ANNS II.3.104. Convert actual edges and glued sheaves in both directions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

namespace Matches
variable (a : Matches B P)
    {M : Modules.Mod (space B)} (b : Framing M)

def entries : A P.sheaf b.family 1 := cm b.family a.sheafIso.hom 1 b.a

theorem closed : d P.sheaf b.family 1 (a.entries b) = 0 := by
  rw [entries,d_cm,b.closed,map_zero]

theorem entries_apply (t : Fin 2 → b.I) (x : meet b.family t) :
    (((a.entries b t).val x).toMul).val =
      atPoint B x (Frame.coeff (b.frame (t 0)) (b.frame (t 1)) (fun _ hx ↦ hx 0)
        (fun _ hx ↦ hx 1)) := rfl

theorem cech_entries (h : Modules.Invertible M) :
    a.cech (lineClass M h) = leg P.sheaf.obj 1 b.total (cl _ (a.closed b)) := by
  rw [a.cech_apply h b,cl_cm]
  rfl

variable {ι : Type} {W : ι → Opens S} (hw : iSup W = ⊤)
    (u : A P.sheaf W 1) (hu : d P.sheaf W 1 u = 0)

def toAtlas : Atlas (space B) where
  I := ι
  U := W
  total := hw
  a := cm W a.sheafIso.inv 1 u
  closed := by rw [d_cm,hu,map_zero]

theorem recover : cm W a.sheafIso.hom 1 (a.toAtlas hw u hu).a = u := by
  funext t
  exact (a.equiv (meet W t)).apply_symm_apply (u t)

theorem cech_toAtlas : a.cech (ofData (a.toAtlas hw u hu)) =
    leg P.sheaf.obj 1 hw (cl u hu) := by
  change globalCoeff a.sheafIso.hom 1 (remark_3_104 _ (ofData _)) = _
  rw [ofData_cech,Atlas.cech,globalCoeff_leg,cl_cm]
  exact congrArg (leg P.sheaf.obj 1 hw) (cl_eq_mk _ _ _ _ (a.recover hw u hu))

theorem derived_toAtlas : a.derived (ofData (a.toAtlas hw u hu)) =
    kappa P.sheaf 1 hw (cl u hu) := by
  rw [derived_apply,cech_toAtlas,global_apply]

end Matches

end ANNS.ChapterII.Ringed.GeometricPic
