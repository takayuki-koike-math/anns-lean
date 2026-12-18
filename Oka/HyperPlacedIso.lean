module

public import Oka.HyperPlacedMap

/-! An invertible coefficient map across an additive functor gives an invertible cochain map, in any degree. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (J : C ⥤ D) [J.Additive]
open HomologicalComplex
variable {X X' : D} {Y Y' : C} (u : X ⟶ J.obj Y) (i : ℤ)

theorem placedMap_iso [IsIso u] : IsIso (placedMap J u i) := by
  have hc : ∀ n, IsIso ((placedMap J u i).hom.f n) := by
    intro n
    by_cases e : n = i
    · subst n
      rw [placedMap_f]
      infer_instance
    · exact (place_off i X n e).isIso (J.map_isZero (place_off i Y n e)) _
  have : IsIso ((CochainComplex.Plus.ι D).map (placedMap J u i)) :=
    Hom.isIso_of_components (placedMap J u i).hom
  exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι D)

def mapPlaced (Y : C) :
    (place D i).obj (J.obj Y) ≅ J.mapCochainComplexPlus.obj ((place C i).obj Y) :=
  let _ := placedMap_iso J (𝟙 (J.obj Y)) i
  asIso (placedMap J (𝟙 (J.obj Y)) i)

theorem mapPlaced_hom (Y : C) :
    (mapPlaced J i Y).hom.hom.f i = (placed i (J.obj Y)).hom ≫ J.map (placed i Y).inv := by
  change (placedMap J (𝟙 (J.obj Y)) i).hom.f i = _
  rw [placedMap_f,id_comp]
end Oka.Grauert.Hyper.Exchange
