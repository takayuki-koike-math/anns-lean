module

public import ANNS.ChapterII.RingedBasics
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Skyscraper

/-! # II.3.98–99. Stalks of inverse images of ring sheaves -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

universe u
variable {X Y : TopCat.{u}}

/-- Combine the left Kan extension formula, invariance under sheafification
and the presheaf inverse image stalk formula. -/
def inverseImageStalk (f : X ⟶ Y) (F : Y.Sheaf CommRingCat.{u}) (x : X) :
    TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X)
      ((TopCat.Sheaf.pullback CommRingCat f).obj F).obj x ≅
    TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := Y) F.obj (f x) := by
  let T := TopCat.Presheaf.stalkFunctor CommRingCat x
  let G := (TopCat.Presheaf.pullback CommRingCat f).obj F.obj
  let i := CategoryTheory.toSheafify (Opens.grothendieckTopology X) G
  have : IsIso (T.map i) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ G
  exact T.mapIso ((TopCat.Sheaf.forget _ _).mapIso
    ((TopCat.Sheaf.pullbackIso CommRingCat f).app F)) ≪≫ (asIso (T.map i)).symm ≪≫
    (TopCat.Presheaf.stalkPullbackIso CommRingCat f F.obj x).symm

theorem germ_point_bijective [Subsingleton X] (x : X) (F : X.Presheaf CommRingCat.{u}) :
    Function.Bijective (F.germ ⊤ x trivial) := by
  constructor
  · intro s t h
    obtain ⟨W,hw,i,j,he⟩ := F.germ_eq x trivial trivial s t h
    have : W = ⊤ := top_unique (fun y _ ↦ (Subsingleton.elim x y) ▸ hw)
    subst W
    rw [Subsingleton.elim i (𝟙 _),Subsingleton.elim j (𝟙 _),op_id,F.map_id] at he
    exact he
  · intro z
    obtain ⟨U,hu,s,rfl⟩ := F.exists_germ_eq z
    have : U = ⊤ := top_unique (fun y _ ↦ (Subsingleton.elim x y) ▸ hu)
    subst U
    exact ⟨s,rfl⟩

def inverseImagePoint [Subsingleton X] (f : X ⟶ Y) (F : Y.Sheaf CommRingCat.{u}) (x : X) :
    ((TopCat.Sheaf.pullback CommRingCat f).obj F).obj.obj (op ⊤) ≅
    TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := Y) F.obj (f x) := by
  let G : X.Presheaf CommRingCat := ((TopCat.Sheaf.pullback CommRingCat f).obj F).obj
  have : IsIso (G.germ ⊤ x trivial) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (germ_point_bijective x G)
  exact asIso (G.germ ⊤ x trivial) ≪≫ inverseImageStalk f F x

end ANNS.ChapterII.Ringed
