module

public import ANNS.ChapterII.HigherDirectLocal
public import ANNS.ChapterII.RingedPoint

/-! # ANNS II.3.100. Higher direct images to a point and ordinary cohomology -/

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

theorem point_exact (Y : RingedSpace.{u}) [Unique Y] :
    PreservesFiniteColimits (sections Y ⊤) := by
  apply (definition_3_38_right _).mpr
  intro S h
  have := h.epi_g
  refine ⟨((definition_3_38_left (sections Y ⊤)).mp inferInstance _ h).1,
    (ModuleCat.epi_iff_surjective _).mpr ?_⟩
  intro z
  obtain ⟨W,i,s,hx,e⟩ := local_lift_of_epi (ring Y) S.g ⊤ z (default : Y) trivial
  have ew : W = ⊤ := top_unique fun y _ ↦ (Subsingleton.elim (default : Y) y) ▸ hx
  subst W
  rw [show (homOfLE i).op = 𝟙 _ from Subsingleton.elim _ _, S.X₃.val.map_id] at e
  exact ⟨s,e⟩

def point_iso [Unique Y] (F : Mod X) (q : ℕ) :
    (sections Y ⊤).obj ((definition_3_100 f q).obj F) ≅
      (restrictCoefficients f ⊤).obj ((sheafCohomology X (ring X) ⊤ q).obj F) := by
  have := point_exact Y
  let I := injectiveResolution F
  let e := ((resolutionImage f I).sc q).mapHomologyIso (sections Y ⊤)
  exact (sections Y ⊤).mapIso (higher_resolution f I q) ≪≫ e.symm ≪≫
    (definition_3_46_resolution (direct f ⋙ sections Y ⊤) I q).symm ≪≫ overIso f ⊤ F q

abbrev toPointMap (M : LocRingSpC) :
    M.space.toRingedSpace ⟶ LocRingSpC.point.space.toRingedSpace :=
  InducedCategory.homMk (LocRingSpC.toPoint M).val.toHom

def higher_to_point (M : LocRingSpC) (F : Mod M.space.toRingedSpace) (q : ℕ) :
    (sections LocRingSpC.point.space.toRingedSpace ⊤).obj
      ((definition_3_100 (toPointMap M) q).obj F) ≅
    (restrictCoefficients (toPointMap M) ⊤).obj
      ((sheafCohomology M.space.toRingedSpace.carrier (ring M.space.toRingedSpace) ⊤ q).obj F) := by
  let : Unique LocRingSpC.point.space.toRingedSpace :=
    ⟨⟨Classical.choice LocRingSpC.one_point.1⟩,fun _ ↦ LocRingSpC.one_point.2.elim _ _⟩
  exact point_iso (toPointMap M) F q

end Ringed.Modules

end ANNS.ChapterII
