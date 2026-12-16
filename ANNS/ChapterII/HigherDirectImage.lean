module

public import ANNS.ChapterII.RingedAdjunction
public import ANNS.ChapterII.FlabbyAcyclic
public import ANNS.ChapterII.LerayComposite

/-! # ANNS II.3.100–101. Higher direct images and the acyclicity of direct images of injectives -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII

universe u

namespace Ringed.Modules

open SheafModules LerayFive
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

instance direct_left : PreservesFiniteLimits (direct f) := (proposition_3_99_iii f).1

instance direct_additive : (direct f).Additive where
  map_add := by intros; rfl

abbrev sections (Y : RingedSpace.{u}) (V : Opens Y) := SheafOfModules.evaluation.{u} (ring Y) (op V)

instance sections_additive (Y : RingedSpace.{u}) (V : Opens Y) : (sections Y V).Additive := by
  unfold sections SheafOfModules.evaluation
  infer_instance

abbrev definition_3_100 (q : ℕ) := (direct f).rightDerived q

def higher_zero : definition_3_100 f 0 ≅ direct f :=
  proposition_3_47_i (direct f)

def higher_resolution {A : Mod X} (I : InjectiveResolution A) (q : ℕ) :
    (definition_3_100 f q).obj A ≅
      (((direct f).mapHomologicalComplex _).obj I.cocomplex).homology q :=
  definition_3_46_resolution (direct f) I q

theorem direct_flabby {A : Mod X} (ha : IsFlabby (ring X) A) :
    IsFlabby (ring Y) ((direct f).obj A) := by
  rw [isFlabby_iff_restrictions_surjective] at *
  intro U V j
  exact ha _ _ ((Opens.map f.hom.base).map (homOfLE j)).le

theorem direct_acyclic (V : Opens Y) : AcyclicImages (direct f) (sections Y V) :=
  fun A _ ↦ flabby_acyclic (ring Y) V (direct_flabby f (injective_isFlabby (ring X) A))

end Ringed.Modules

end ANNS.ChapterII
