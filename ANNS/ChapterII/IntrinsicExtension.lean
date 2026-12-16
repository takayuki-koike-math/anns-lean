module

public import ANNS.ChapterII.IntrinsicCohomology
public import ANNS.ChapterII.SupportChangeCompare

/-! # ANNS II.3.74. Extension on the intrinsic groups of nested opens. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

abbrev whole (q : ℕ) := LocalSequence.supportGroups R (Supports.compact X) q

theorem top_sets : (withinOpen (⊤ : Opens X)).sets ⊆ (Supports.compact X).sets :=
  fun _ h ↦ h.1

theorem sets_top : (Supports.compact X).sets ⊆ (withinOpen (⊤ : Opens X)).sets :=
  fun _ h ↦ ⟨h,fun _ _ ↦ trivial⟩

def wholeModules (q : ℕ) :
    cohomologyWithSupports R (withinOpen ⊤) q ≅ compactCohomology R q where
  hom := enlargeH R top_sets q
  inv := enlargeH R sets_top q
  hom_inv_id := (enlargeH_comp R top_sets sets_top q).trans (enlargeH_id R _ q)
  inv_hom_id := (enlargeH_comp R sets_top top_sets q).trans (enlargeH_id R _ q)

def wholeIso (q : ℕ) : groups R ⊤ q ≅ whole R q :=
  CategoryTheory.Functor.isoWhiskerRight (wholeModules R q) (underlying R ⊤)

def extend (i : U ≤ V) (q : ℕ) :
    (localGroups R U q).obj F ⟶ (localGroups R V q).obj F :=
  (comparison R U q).inv.app F ≫ extendH R F i q ≫ (comparison R V q).hom.app F

def toAmbient (U : Opens X) (q : ℕ) :
    (localGroups R U q).obj F ⟶ (whole R q).obj F :=
  (comparison R U q).inv.app F ≫ extendH R F le_top q ≫ (wholeIso R q).hom.app F

theorem extend_comp (i : U ≤ V) (j : V ≤ T) (q : ℕ) :
    extend R F i q ≫ extend R F j q = extend R F (i.trans j) q := by
  simp only [extend,Category.assoc,Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc (extendH R F i q), extendH_comp]

theorem extend_toAmbient (i : U ≤ V) (q : ℕ) :
    extend R F i q ≫ toAmbient R F V q = toAmbient R F U q := by
  simp only [extend,toAmbient,Category.assoc,Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc (extendH R F i q),extendH_comp]

theorem extend_id (q : ℕ) : extend R F (le_refl W) q = 𝟙 _ := by
  have e : extendH R F (le_refl W) q = 𝟙 _ := by
    rw [extendH_eq,enlargeH_id,NatTrans.id_app,CategoryTheory.Functor.map_id]
    rfl
  rw [extend,e,Category.id_comp,Iso.inv_hom_id_app]

variable {F} {G : SheafOfModules.{u} R} (f : F ⟶ G)

theorem extend_natural (i : U ≤ V) (q : ℕ) :
    (localGroups R U q).map f ≫ extend R G i q =
      extend R F i q ≫ (localGroups R V q).map f := by
  rw [extend,extend,← Category.assoc,(comparison R U q).inv.naturality,
    Category.assoc,Category.assoc ((comparison R U q).inv.app F),
    Category.assoc (extendH R F i q),
    ← Category.assoc ((groups R U q).map f),CompactMV.extend_natural,Category.assoc,
    compare_natural]

theorem toAmbient_natural (U : Opens X) (q : ℕ) :
    (localGroups R U q).map f ≫ toAmbient R G U q =
      toAmbient R F U q ≫ (whole R q).map f := by
  simp only [toAmbient,Category.assoc,← NatTrans.naturality]
  rw [← Category.assoc ((localGroups R U q).map f),(comparison R U q).inv.naturality,
    Category.assoc,← Category.assoc ((groups R U q).map f),CompactMV.extend_natural,
    Category.assoc]

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
