module

public import ANNS.ChapterII.RingedBasics
public import ANNS.ChapterII.ExactnessCriteria
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Topology.Sheaves.Module
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules

/-! # II.3.99. Inverse image, pullback of modules and direct image on ringed spaces

The exactness assertions use the definitions of II.3.38. Mathlib constructs
the adjoint for modules on ringed sites, so no scheme hypothesis is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

namespace Modules
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

abbrev ring (X : RingedSpace.{u}) :=
  (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj X.sheaf

abbrev Mod (X : RingedSpace.{u}) := SheafOfModules.{u} (ring X)

def mapRing : ring Y ⟶ ((Opens.map f.hom.base).sheafPushforwardContinuous _ _ _).obj
    (ring X) where
  hom := CategoryTheory.Functor.whiskerRight f.hom.c _

def direct : Mod X ⥤ Mod Y := SheafOfModules.pushforward (mapRing f)

def inverse : Mod Y ⥤ Mod X := SheafOfModules.pullback (mapRing f)

theorem proposition_3_99_i :
    ExactFunctor (TopCat.Sheaf.pullback AddCommGrpCat.{u} f.hom.base) := by
  constructor
  · let : RepresentablyFlat (Opens.map f.hom.base) := inferInstance
    unfold TopCat.Sheaf.pullback
    apply CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits
  · infer_instance

def proposition_3_99_ii : inverse f ⊣ direct f :=
  SheafOfModules.pullbackPushforwardAdjunction (mapRing f)

def homEquiv (G : Mod Y) (F : Mod X) :
    ((inverse f).obj G ⟶ F) ≃ (G ⟶ (direct f).obj F) :=
  (proposition_3_99_ii f).homEquiv G F

theorem proposition_3_99_iii : LeftExact (direct f) ∧ RightExact (inverse f) := by
  let := (proposition_3_99_ii f).isLeftAdjoint
  let := (proposition_3_99_ii f).isRightAdjoint
  exact ⟨inferInstance,inferInstance⟩

def pullback_structure : (inverse f).obj (SheafOfModules.unit (ring Y)) ≅
    SheafOfModules.unit (ring X) :=
  asIso (SheafOfModules.pullbackObjUnitToUnit (mapRing f))

end Modules
end ANNS.ChapterII.Ringed
