module

public import ANNS.ChapterII.GeometricPicUnits
public import ANNS.ChapterII.ContinuousAtlasForget

/-! # ANNS II.3.104. The geometric units in Čech and derived cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 680000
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

def equiv (U : Opens S) : Section B U ≃+ P.group U :=
  AddEquiv.ofBijective (a.read U)
    ⟨Function.LeftInverse.injective a.write_read,Function.RightInverse.surjective a.read_write⟩

def sheafIso : units (space B) ≅ P.sheaf :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun U ↦
    AddEquiv.toAddCommGrpIso (X := (units (space B)).obj.obj U) (Y := P.sheaf.obj.obj U)
      (a.equiv U.unop)) (fun _ ↦ rfl))

def cech : Pic (space B) ≃+ Global P.sheaf 1 :=
  let i := (globalFunctor S 1).mapIso a.sheafIso
  (remark_3_104 (space B)).trans (AddEquiv.ofBijective i.hom.hom
    ((ConcreteCategory.isIso_iff_bijective i.hom).mp inferInstance))

theorem cech_apply {M : Modules.Mod (space B)} (h : Modules.Invertible M) (b : Framing M) :
    a.cech (lineClass M h) =
      leg P.sheaf.obj 1 b.atlas.total (hm b.atlas.U a.sheafIso.hom 1 (cl _ b.atlas.closed)) := by
  change globalCoeff a.sheafIso.hom 1 (remark_3_104 _ (lineClass M h)) = _
  rw [remark_3_104_apply h b,Atlas.cech,globalCoeff_leg]

def derived : Pic (space B) ≃+ Hs P.sheaf 1 := by
  have := global_degree_one_iso P.sheaf
  exact a.cech.trans (AddEquiv.ofBijective (globalMap P.sheaf 1).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance))

theorem derived_apply (p : Pic (space B)) :
    a.derived p = globalMap P.sheaf 1 (a.cech p) := rfl
end Matches

end ANNS.ChapterII.Ringed.GeometricPic
