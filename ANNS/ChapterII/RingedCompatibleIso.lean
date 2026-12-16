module

public import ANNS.ChapterII.RingedCategory

/-! # ANNS Mini-Exercise II.3.94. Inverses and the category of locally ringed spaces over ℂ. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Ringed.LocRingSpC

open AlgebraicGeometry
variable {X Y Z W : LocRingSpC}

/-- The scalar condition can be checked in either direction. -/
theorem compatible_inv (e : X.space ≅ Y.space) (h : Compatible X Y e.hom) :
    Compatible Y X e.inv := by
  intro z
  let test : (Y.space ⟶ Y.space) → Sections Y.space ⊤ :=
    fun g ↦ g.c.app (op ⊤) (Y.scalar z)
  have w := congrArg test e.inv_hom_id
  change e.inv.c.app (op ⊤) (e.hom.c.app (op ⊤) (Y.scalar z)) = Y.scalar z at w
  rw [h z] at w
  exact w

theorem compatible_inv_iff (e : X.space ≅ Y.space) :
    Compatible Y X e.inv ↔ Compatible X Y e.hom :=
  ⟨compatible_inv e.symm, compatible_inv e⟩

/-- An ambient isomorphism preserving constants already lifts to the category
of Mini-Exercise II.3.94. -/
def liftIso (e : X.space ≅ Y.space) (h : Compatible X Y e.hom) : X ≅ Y where
  hom := ⟨e.hom,h⟩
  inv := ⟨e.inv,compatible_inv e h⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

theorem liftIso_forget (e : X.space ≅ Y.space) (h : Compatible X Y e.hom) :
    forget.mapIso (liftIso e h) = e := by
  apply Iso.ext
  rfl

/-- Characterization using global constants, equivalently constants on each open
by `compatible_iff`. -/
def isoEquiv (X Y : LocRingSpC) :
    (X ≅ Y) ≃ { e : X.space ≅ Y.space // Compatible X Y e.hom } where
  toFun e := ⟨forget.mapIso e,e.hom.property⟩
  invFun e := liftIso e.val e.property
  left_inv e := by
    apply Iso.ext
    exact Subtype.ext rfl
  right_inv e := Subtype.ext (liftIso_forget _ _)

theorem mini_exercise_3_94_isIso (f : X ⟶ Y) :
    IsIso f ↔ IsIso (forget.map f) := by
  constructor
  · intro h
    infer_instance
  · intro h
    let e := liftIso (X := X) (Y := Y) (asIso (forget.map f)) f.property
    exact ⟨⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩

/-- In particular the forgetful functor reflects isomorphisms in the sense of mathlib. -/
instance : forget.ReflectsIsomorphisms where
  reflects _ _ f {h} := (mini_exercise_3_94_isIso f).mpr h

def inverseOver (f : X ⟶ Y) [h : IsIso (forget.map f)] : Y ⟶ X :=
  letI := (mini_exercise_3_94_isIso f).mpr h
  inv f

theorem inv_forget (f : X ⟶ Y) [h : IsIso (forget.map f)] :
    forget.map (inverseOver f) = inv (forget.map f) :=
  letI := (mini_exercise_3_94_isIso f).mpr h
  forget.map_inv f

theorem comp_inverseOver (f : X ⟶ Y) [h : IsIso (forget.map f)] :
    f ≫ inverseOver f = 𝟙 X :=
  letI := (mini_exercise_3_94_isIso f).mpr h
  IsIso.hom_inv_id f

theorem inverseOver_comp (f : X ⟶ Y) [h : IsIso (forget.map f)] :
    inverseOver f ≫ f = 𝟙 Y :=
  letI := (mini_exercise_3_94_isIso f).mpr h
  IsIso.inv_hom_id f

end ANNS.ChapterII.Ringed.LocRingSpC
