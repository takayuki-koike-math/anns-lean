module

public import ANNS.ChapterII.RingedFree
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! # II.3.105–106. Tensor products on ringed spaces and algebraic flatness

We sheafify the objectwise tensor product over the structure presheaf. This
definition does not use a geometric flat structure, as in Remark II.3.106.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Modules
open SheafOfModules
universe u

variable {X : RingedSpace.{u}}

open MonoidalCategory

abbrev pre (X : RingedSpace.{u}) := PresheafOfModulesOfCommRing.{u} X.presheaf

abbrev underlying (X : RingedSpace.{u}) : Mod X ⥤ pre X := SheafOfModules.forget (ring X)

abbrev sheafify (X : RingedSpace.{u}) : pre X ⥤ Mod X :=
  PresheafOfModules.sheafification (R₀ := (ring X).obj) (R := ring X) (𝟙 (ring X).obj)

def tensor (M : Mod X) : Mod X ⥤ Mod X :=
  underlying X ⋙ tensorRight ((underlying X).obj M) ⋙ sheafify X

def Flat (M : Mod X) : Prop := ExactFunctor (tensor M)

theorem definition_3_105 (M : Mod X) :
    Flat M ↔ LeftExact (tensor M) ∧ RightExact (tensor M) := Iff.rfl

def tensorUnit (X : RingedSpace.{u}) : tensor (unit (ring X)) ≅ 𝟭 (Mod X) := by
  refine NatIso.ofComponents (fun M ↦
    (sheafify X).mapIso (ρ_ ((underlying X).obj M)) ≪≫
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (ring X).obj)).counit).app M) ?_
  intro M N f
  dsimp only [Iso.trans_hom,Functor.mapIso_hom,Functor.id_map]
  change (sheafify X).map ((underlying X).map f ▷ 𝟙_ (pre X)) ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp,rightUnitor_naturality,Functor.map_comp,Category.assoc]
  exact congrArg ((sheafify X).map (ρ_ ((underlying X).obj M)).hom ≫ ·)
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ring X).obj)).counit.naturality f)

theorem unit_flat (X : RingedSpace.{u}) : Flat (unit (ring X)) :=
  ⟨preservesFiniteLimits_of_natIso (tensorUnit X).symm,
    preservesFiniteColimits_of_natIso (tensorUnit X).symm⟩

end Modules
end ANNS.ChapterII.Ringed
